module

public import DCH.IntervalTree.VisibleMoves
public import DCH.IntervalTree.ChunkLifetime
import Mathlib.Tactic

/-! The geometric precondition for spending a witness coin is established
from the actual before/after block envelopes and the physical spans. An
external deletion issues its coins before the resurfacing lines are moved. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Ledger
open Envelope Finset JoinDelete
open scoped Classical

def Hidden (S held : Finset Point) := (S ∩ held) \ vertexFinset S
def Safe (s : Ledger) (S held : Finset Point) (span : Point → Set ℝ) :=
  ∀ q ∈ Hidden S held, s.Protected (fun _ => S) span q

def newHidden (S T held : Finset Point) := ((vertexFinset S ∩ held) \ vertexFinset T)
def promoteBlock (s : Ledger) (S T held : Finset Point) :=
  s.promote (UpperChain S) (newHidden S T held)

/-- Newly hidden stored lines acquire witnesses from their old envelope.
All previously hidden lines keep their certificates when the block grows. -/
theorem promote_safe (s : Ledger) (S T held : Finset Point) (included : S ⊆ T)
    (span : Point → Set ℝ) (old : Safe s S held span)
    (fits : ∀ q ∈ vertexFinset S, q ∈ held → activity S q ⊆ span q) :
    ∀ q ∈ S, q ∈ Hidden T held → (promoteBlock s S T held).Protected (fun _ => T) span q := by
  intro q member hidden
  obtain ⟨inn,off⟩ := mem_sdiff.mp hidden
  have stored := (mem_inter.mp inn).2
  by_cases visible : q ∈ vertexFinset S
  · have fresh : q ∈ newHidden S T held := mem_sdiff.mpr ⟨mem_inter.mpr ⟨visible,stored⟩,off⟩
    obtain ⟨a,b,cut⟩ := List.append_of_mem (mem_upperChain.mpr (mem_vertexFinset.mp visible))
    exact issue_neighbors s cut ((upperChain_increasing S).imp fun z e => z.ne (congrArg Prod.fst e))
      fresh (vertex_links cut) included (fits _ visible stored)
  · have untouched : q ∉ newHidden S T held := fun hit => visible (mem_inter.mp (mem_sdiff.mp hit).1).1
    obtain coin|⟨sub,keep⟩ := old q (mem_sdiff.mpr ⟨mem_inter.mpr ⟨member,stored⟩,visible⟩)
    · exact .inl coin
    · apply Or.inr
      unfold promoteBlock; rw [promote_row,ite_eq_right untouched]
      exact ⟨sub.trans included,keep⟩

/-- A promotion of another live block leaves every row outside that
block untouched. -/
theorem promote_outside {s : Ledger} {S T held O other : Finset Point} (apart : Disjoint S O)
    {span : Point → Set ℝ} (start : Safe s O other span) : Safe (promoteBlock s S T held) O other span := by
  intro q h
  have member := (mem_inter.mp (mem_sdiff.mp h).1).1
  have off : q ∉ newHidden S T held := by
    intro yes
    exact disjoint_left.mp apart (upperVertices_subset _ (mem_vertexFinset.mp (mem_inter.mp (mem_sdiff.mp yes).1).1)) member
  obtain coin|⟨sub,fit⟩ := start q h
  · exact .inl coin
  · apply Or.inr
    unfold promoteBlock; rw [promote_row,ite_eq_right off]
    exact ⟨sub,fit⟩

theorem barrier_safe {s : Ledger} {S held B : Finset Point} {span : Point → Set ℝ}
    (v : Safe s S held span) (aligned : S ⊆ B ∨ Disjoint S B) : Safe (s.barrier B) S held span := by
  intro q h
  have member := (mem_inter.mp (mem_sdiff.mp h).1).1
  rcases aligned with inside|apart
  · exact .inl (mem_union_right _ (inside member))
  · obtain coin|⟨sub,fit⟩ := v q h
    · exact .inl (mem_union_left _ coin)
    · have off : q ∉ B := fun hit => disjoint_left.mp apart member hit
      have unchanged : (s.barrier B).row q = s.row q := by
        ext w; simp only [row_mem,barrier,mem_filter,off,not_false_eq_true,true_and,and_iff_left_iff_imp]
        exact fun hw hb => disjoint_left.mp apart (sub ((row_mem ..).mpr hw)) hb
      exact .inr ⟨unchanged ▸ sub,unchanged ▸ fit⟩

theorem Safe.relax {s : Ledger} {S kept held : Finset Point} {old new : Point → Set ℝ}
    (h : Safe s S held old) (survivors : kept ⊆ held)
    (wide : ∀ q ∈ Hidden S kept, old q ⊆ new q) : Safe s S kept new := by
  intro q hq
  obtain ⟨inn,off⟩ := mem_sdiff.mp hq
  have m := mem_inter.mp inn
  obtain coin|⟨inside,fit⟩ := h q (mem_sdiff.mpr ⟨mem_inter.mpr ⟨m.1,survivors m.2⟩,off⟩)
  · exact .inl coin
  · exact .inr ⟨inside,fit.trans (wide _ hq)⟩

def resurfacingMoves (S held : Finset Point) (w : Point) (span : Point → Set ℝ) :=
  (newlyVisible S (S.erase w)).filter fun q => q ∈ held ∧ ¬ activity (S.erase w) q ⊆ span q

@[simp] theorem resurfacing_mem (S held : Finset Point) (w q : Point) (span : Point → Set ℝ) :
    q ∈ resurfacingMoves S held w span ↔ q ∈ vertexFinset (S.erase w) ∧ q ∉ vertexFinset S ∧
      q ∈ held ∧ ¬ activity (S.erase w) q ⊆ span q := by
  simp [resurfacingMoves,newlyVisible,and_comm,and_left_comm]

theorem resurfacing_nodup (S held : Finset Point) (w : Point) (span : Point → Set ℝ) :
    (resurfacingMoves S held w span).Nodup :=
  ((upperChain_increasing (S.erase w)).imp fun h e => h.ne (congrArg Prod.fst e)).filter _ |>.filter _

theorem spend_others {s : Ledger} {q p : Point} (ne : q ≠ p) {block span} (h : s.Protected block span q) :
    (s.spend p).Protected block span q := by
  rcases h with coin|⟨sub,fit⟩
  · exact .inl (mem_erase.mpr ⟨ne,coin⟩)
  · have same : (s.spend p).row q = s.row q := by ext; simp [spend,ne]
    exact .inr ⟨same ▸ sub,same ▸ fit⟩

theorem spend_checked (s : Ledger) (ps : List Point) (nd : ps.Nodup) (paid : ∀ p ∈ ps, p ∈ s.coins) :
    Event.checked s (ps.map Event.forced) := by
  induction ps generalizing s with
  | nil => trivial
  | cons q ps ih =>
    have distinct := List.nodup_cons.mp nd
    refine ⟨paid _ List.mem_cons_self,ih _ distinct.2 ?_⟩
    intro p hp
    exact mem_erase.mpr ⟨fun e => distinct.1 (e ▸ hp),paid p (List.mem_cons_of_mem _ hp)⟩

theorem keep_protected (s : Ledger) (ps : List Point) {q : Point} (apart : q ∉ ps) {block span}
    (h : s.Protected block span q) : (Event.advance s (ps.map Event.forced)).Protected block span q := by
  induction ps generalizing s with
  | nil => exact h
  | cons p ps ih =>
    have ne : q ≠ p := fun eq => apart (eq ▸ List.mem_cons_self)
    exact ih _ (fun h => apart (List.mem_cons_of_mem _ h)) (spend_others ne h)

/-- After an external erasure, the points actually resurfacing outside
their stored spans each own an unspent coin. No coin premise on the
deletion trace is needed. The hidden survivors retain the invariant. -/
theorem erase_safe (s : Ledger) (S held : Finset Point) (w : Point) (span : Point → Set ℝ)
    (v : Safe s S held span) :
    let es := Event.erase w :: (resurfacingMoves S held w span).map Event.forced
    Event.checked s es ∧ Safe (Event.advance s es) (S.erase w) (held.erase w) span := by
  let moves := resurfacingMoves S held w span
  have coins (q) (hq : q ∈ moves) : q ∈ (s.eraseWitness w).coins := by
    obtain ⟨on,hidden,stored,bad⟩ := (resurfacing_mem ..).mp hq
    have ⟨ne,member⟩ := mem_erase.mp (upperVertices_subset _ (mem_vertexFinset.mp on))
    have start := v q (mem_sdiff.mpr ⟨mem_inter.mpr ⟨member,stored⟩,hidden⟩)
    exact must_pay (erase_protected s ne start) bad
  refine ⟨⟨trivial,spend_checked _ moves (resurfacing_nodup ..) coins⟩,?_⟩
  intro q hq
  obtain ⟨m,off⟩ := mem_sdiff.mp hq
  have ⟨mS,mH⟩ := mem_inter.mp m
  have ⟨ne,member⟩ := mem_erase.mp mS
  have prev : q ∉ vertexFinset S := fun h => off (mem_vertexFinset.mpr (Merger.upperVertex_persists
    (upperClosure_mono (show (↑(S.erase w) : Set Point) ⊆ S from erase_subset ..)) (mem_vertexFinset.mp h) mS))
  have old := v q (mem_sdiff.mpr ⟨mem_inter.mpr ⟨member,(mem_erase.mp mH).2⟩,prev⟩)
  exact keep_protected _ moves (fun hm => off ((resurfacing_mem ..).mp hm).1) (erase_protected s ne old)

end DCH.IntervalTree.Ledger
