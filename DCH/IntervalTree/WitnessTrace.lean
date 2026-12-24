module

public import DCH.IntervalTree.PromotionWitnesses
import Mathlib.Tactic

/-! Generate a witness schedule directly from block carries, external
deletions and physical span changes. The enabling condition of a forced
coin withdrawal is a consequence of the envelope and span invariants. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Ledger
open Finset Envelope
open scoped Classical

structure Population where
  blocks : Finset (Finset Point)
  retained : Finset Point
  span : Point → Set ℝ

def Population.Safe (w : Population) (s : Ledger) :=
  ∀ B ∈ w.blocks, Ledger.Safe s B w.retained w.span

inductive Change
  | singleton (p : Point)
  | join (selected : Finset (Finset Point)) (rank : ℕ)
  | erase (B : Finset Point) (p : Point)
  | place (retained : Finset Point) (spans : Point → Set ℝ)

def Population.after (w : Population) : Change → Population
  | .singleton p => ⟨insert {p} w.blocks,insert p w.retained,Function.update w.span p Set.univ⟩
  | .join selected _ => {w with blocks := insert (selected.biUnion id) (w.blocks \ selected)}
  | .erase B p => {w with blocks := insert (B.erase p) (w.blocks.erase B),retained := w.retained.erase p}
  | .place new spans => {w with retained := new,span := spans}

def Population.updates (w : Population) : Change → List (ℕ × Update)
  | .singleton _ | .place _ _ => []
  | .join selected k => [(k,.promote (envelopeList selected) (selected.biUnion id) (hiddenByMerge selected w.retained))]
  | .erase B p => (0,.remove p)::(resurfacingMoves B w.retained p w.span).map (fun a => (0,.force a))

/-- This guard concerns only the block partition and the addresses
occupied by lines. It does not mention the ghost ledger. -/
def Population.Allows (w : Population) : Change → Prop
  | .singleton p => p ∉ w.blocks.biUnion id
  | .join selected _ => selected ⊆ w.blocks ∧ (↑w.blocks : Set (Finset Point)).Pairwise Disjoint ∧
      ∀ B ∈ selected, ∀ q ∈ vertexFinset B, q ∈ w.retained → activity B q ⊆ w.span q
  | .erase B p => B ∈ w.blocks ∧ p ∈ B ∧ (↑w.blocks : Set (Finset Point)).Pairwise Disjoint
  | .place new spans => ∀ B ∈ w.blocks, ∀ p ∈ Hidden B new, p ∈ w.retained ∧ w.span p ⊆ spans p

private theorem force_compilation (stride : ℕ) (ps : List Point) :
    compile stride (ps.map (fun p => (0,Update.force p))) = ps.map Event.forced := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih,Update.events]

private theorem outside_group {bs : Finset (Finset Point)} {chosen : Finset (Finset Point)} {B : Finset Point}
    (within : chosen ⊆ bs) (apart : (↑bs : Set (Finset Point)).Pairwise Disjoint)
    (old : B ∈ bs) (out : B ∉ chosen) : Disjoint B (chosen.biUnion id) := by
  rw [disjoint_left]; intro p hp member
  obtain ⟨C,hC,m⟩ := mem_biUnion.mp member
  exact disjoint_left.mp (apart old (within hC) (fun e => out (e ▸ hC))) hp m

private theorem hidden_live {bs : Finset (Finset Point)} {S : Finset Point} {p : Point}
    (member : p ∈ hiddenByMerge bs S) : p ∈ bs.biUnion id := by
  obtain ⟨B,hB,v⟩ := mem_biUnion.mp (mem_inter.mp (mem_sdiff.mp member).1).1
  exact mem_biUnion.mpr ⟨B,hB,upperVertices_subset _ (mem_vertexFinset.mp v)⟩

theorem change_ok (w : Population) (s : Ledger) (k : ℕ) (c : Change) (start : w.Safe s) (allowed : w.Allows c) :
    let es := compile k (w.updates c)
    Event.checked s es ∧ (w.after c).Safe (Event.advance s es) := by
  cases c with
  | singleton p =>
    refine ⟨trivial,?_⟩
    intro B hB q hq
    obtain ⟨m,off⟩ := mem_sdiff.mp hq
    obtain ⟨inB,held⟩ := mem_inter.mp m
    rcases mem_insert.mp hB with rfl|old
    · rw [mem_singleton.mp inB] at off
      obtain ⟨v⟩ := Kinetic.rightAnswer_exists ({p} : Finset Point) (singleton_nonempty p) 0
      have vertex : v.line ∈ vertexFinset {p} := mem_vertexFinset.mpr (v.rightActive.vertex v.stored)
      rw [mem_singleton.mp v.stored] at vertex
      exact (off vertex).elim
    · have absent : p ∉ B := fun m => allowed (mem_biUnion.mpr ⟨B,old,m⟩)
      have diff : q ≠ p := fun e => absent (e ▸ inB)
      have kept := (mem_insert.mp held).resolve_left diff
      rcases start _ old q (mem_sdiff.mpr ⟨mem_inter.mpr ⟨inB,kept⟩,off⟩) with hit|⟨sub,fit⟩
      · exact .inl hit
      · exact .inr ⟨sub,by change activity (s.row q) q ⊆ Function.update w.span p Set.univ q; simpa [Function.update_of_ne diff] using fit⟩
  | place kept spans =>
    refine ⟨trivial,?_⟩
    intro B hB q hidden
    obtain ⟨old,wide⟩ := allowed B hB q hidden
    obtain ⟨m,off⟩ := mem_sdiff.mp hidden
    rcases start B hB q (mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp m).1,old⟩,off⟩) with hit|⟨sub,fit⟩
    · exact .inl hit
    · exact .inr ⟨sub,fit.trans wide⟩
  | join src rank =>
    let T := src.biUnion id
    let ns := s.promote (envelopeList src) (hiddenByMerge src w.retained)
    obtain ⟨within,apart,fits⟩ := allowed
    have per (B) (inNew : B ∈ (w.after (.join src rank)).blocks) :
        Ledger.Safe ns B w.retained w.span ∧ (B ⊆ T ∨ Disjoint B T) := by
      rcases mem_insert.mp inNew with rfl|inOld
      · exact ⟨merged_safe s src w.retained w.span (fun b h => start b (within h)) fits,.inl (subset_refl _)⟩
      obtain ⟨old,out⟩ := mem_sdiff.mp inOld
      have disj := outside_group within apart old out
      refine ⟨?_,.inr disj⟩
      intro q hm
      have notSrc : q ∉ hiddenByMerge src w.retained := fun e =>
        disjoint_left.mp disj (mem_inter.mp (mem_sdiff.mp hm).1).1 (hidden_live e)
      rcases start B old q hm with hit|⟨sub,fit⟩
      · exact .inl hit
      · apply Or.inr; dsimp [ns]; rw [promote_row,ite_eq_right notSrc]; exact ⟨sub,fit⟩
    by_cases bar : rank % k = 0
    · simp only [Population.updates,compile_cons,Update.events,bar,ite_true,List.cons_append,List.nil_append]
      refine ⟨⟨trivial,trivial,trivial⟩,?_⟩
      intro B hb; exact barrier_safe (per B hb).1 (per B hb).2
    · simp only [Population.updates,compile_cons,Update.events,bar,ite_false,List.cons_append,List.nil_append]
      exact ⟨⟨trivial,trivial⟩,fun B hb => (per B hb).1⟩
  | erase B p =>
    obtain ⟨hB,member,apart⟩ := allowed
    let moves := resurfacingMoves B w.retained p w.span
    have ev : compile k (w.updates (.erase B p)) = Event.erase p :: (moves.map Event.forced) := by
      simp [Population.updates,Update.events,force_compilation,moves]
    rw [ev]
    have ⟨enabled,new⟩ := erase_safe s B w.retained p w.span (start B hB)
    refine ⟨enabled,?_⟩
    intro C hC
    rcases mem_insert.mp hC with rfl|outside
    · exact new
    obtain ⟨distinct,old⟩ := mem_erase.mp outside
    have disj := apart old hB distinct
    have missed : p ∉ C := fun en => disjoint_left.mp disj en member
    intro q hq
    obtain ⟨live,off⟩ := mem_sdiff.mp hq
    obtain ⟨inC,hold⟩ := mem_inter.mp live
    obtain ⟨ne,kept⟩ := mem_erase.mp hold
    have prior := start C old q (mem_sdiff.mpr ⟨mem_inter.mpr ⟨inC,kept⟩,off⟩)
    have cert := erase_protected s ne prior
    have other : q ∉ moves := fun hm => disjoint_left.mp disj inC ((erase_subset _ B)
      (upperVertices_subset _ (mem_vertexFinset.mp ((resurfacing_mem ..).mp hm).1)))
    change (Event.advance (s.eraseWitness p) (moves.map Event.forced)).Protected (fun _ => C) w.span q
    exact keep_protected _ moves other (by simpa [erase_eq_of_notMem missed] using cert)

def Population.history (w : Population) : List Change → List (ℕ × Update)
  | [] => []
  | c::cs => w.updates c ++ (w.after c).history cs

def Population.Legal (w : Population) : List Change → Prop
  | [] => True
  | c::cs => w.Allows c ∧ (w.after c).Legal cs

private theorem checked_append (s : Ledger) (es fs : List Event) :
    Event.checked s (es++fs) ↔ Event.checked s es ∧ Event.checked (Event.advance s es) fs := by
  induction es generalizing s with
  | nil => simp [Event.checked,Event.advance]
  | cons e es ih => simp [Event.checked,Event.advance,ih,and_assoc]

theorem history_checked (w : Population) (s : Ledger) (k : ℕ) (cs : List Change)
    (within : w.Legal cs) (start : w.Safe s) : Event.checked s (compile k (w.history cs)) := by
  induction cs generalizing w s with
  | nil => trivial
  | cons c cs ih =>
    have ok := change_ok w s k c start within.1
    rw [Population.history,compile,List.flatMap_append,checked_append]
    exact ⟨ok.1,ih _ _ within.2 ok.2⟩

/-- Scheduled actual carries and their physical resurfacing batches
satisfy the asymmetric forced-deletion bound. -/
theorem history_forced (h b : ℕ) (handlesSet : Finset Point) (cs : List Change)
    (initial : Population) (empty : initial.blocks = ∅) (legal : initial.Legal cs)
    (schedule : Scheduled h (fun _ => 0) (initial.history cs))
    (handles : ∀ k old B H, (k,Update.promote old B H) ∈ initial.history cs → B ⊆ handlesSet) :
    let events := compile (h/(b+1)+1) (initial.history cs)
    (events.map Event.cost).sum ≤ handlesSet.card*b + 2*(h/(b+1)+1)*deletions events :=
  scheduled_forced_moves h b handlesSet _ schedule handles (history_checked initial _ _ cs legal
    (fun B hB => (Finset.notMem_empty B (empty ▸ hB)).elim))

end DCH.IntervalTree.Ledger
