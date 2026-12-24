module

public import DCH.Merger.CreateTapeSources
public import DCH.Merger.Machine.CreateTapeLabels
import Mathlib.Tactic

/-! Advance the old clipped cursor and the extent cursor once, in increasing order. Read the label from a matching buffered row, or from a jumped input at the current extent. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Cslib.Algorithms.Lean
open Set ApplyShortcuts ShortcutRuns
open scoped Classical


namespace ClipAccess
variable {heap : Storage} {root : ℕ} {xs pre post mid : List Cell} {u w : Cell}
  {p : Point} {get : Point → EdgeNames} {T : Finset Point} {H : Finset Shortcut}
  {old : List CutGuard} {g : CutGuard}

open CreateShortcuts
variable {labels : List EdgeNames} {ps ys : List Point} {K : Finset Shortcut}

open MarkerGap
open ShortcutGuardScan (Ordered CutHits)
variable {links : CutGuard → ShortcutRuns.Links} {fetch : CutGuard → Point → EdgeNames}

def skipRows (p : Point) (ps : List Point) := readWhile (fun q : Point => decide (q.1<p.1)) ps
def skipCuts (p : Point) (old : List CutGuard) := readWhile (fun g : CutGuard => decide (g.hi<p.1)) old

def hiddenName (fetch : CutGuard → Point → EdgeNames) (p : Point) : List CutGuard → EdgeNames
  | [] => none
  | g::_ => fetch g p

def pickName (get : Point → EdgeNames) (fetch : CutGuard → Point → EdgeNames)
    (p : Point) (ps : List Point) (old : List CutGuard) : EdgeNames :=
  match ps with
  | [] => hiddenName fetch p old
  | q::_ => if p=q then get q else hiddenName fetch p old

/-- A jump, comparisons and the label copy cost at most 96 ticks
per output. Each cursor pays separately for advances and end tests. -/
def transfer (get : Point → EdgeNames) (fetch : CutGuard → Point → EdgeNames) :
    List Point → List CutGuard → List Point → TimeM ℕ (List EdgeNames)
  | _,_,[] => do
    TimeM.tick 1
    pure []
  | ps,old,p::ys => do
    let s := skipRows p ps
    let t := skipCuts p old
    TimeM.tick (8*s.visits+8*t.visits+96)
    let tag := pickName get fetch p s.rest t.rest
    let tail ← transfer get fetch s.rest t.rest ys
    pure (tag::tail)

theorem transfer_cost (get : Point → EdgeNames) (fetch : CutGuard → Point → EdgeNames)
    (ps : List Point) (old : List CutGuard) (ys : List Point) :
    (transfer get fetch ps old ys).time≤8*ps.length+8*old.length+112*ys.length+1 := by
  induction ys generalizing ps old with
  | nil => simp [transfer]
  | cons p ys ih =>
    have a : (skipRows p ps).taken.length+(skipRows p ps).rest.length=ps.length ∧
        (skipRows p ps).visits=(skipRows p ps).taken.length+1 := readWhile_cost _ _
    have b : (skipCuts p old).taken.length+(skipCuts p old).rest.length=old.length ∧
        (skipCuts p old).visits=(skipCuts p old).taken.length+1 := readWhile_cost _ _
    have := ih (skipRows p ps).rest (skipCuts p old).rest
    simp only [transfer,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,List.length_cons]
    omega

structure Supplied (xs : List Cell) (get : Point → EdgeNames) (links : CutGuard → ShortcutRuns.Links)
    (fetch : CutGuard → Point → EdgeNames) (ps : List Point) (old : List CutGuard) (ys : List Point) : Prop where
  rows : Sorted ps
  extents : Ordered old
  earlier : ∀p∈ps,NamesAt xs p (get p)
  jump : ∀g∈old,∀p∈(links g).samples,CutHits g p ∧ NamesAt xs p (fetch g p)
  source : ∀p∈ys,p∈ps ∨ ∃g∈old,p∈(links g).samples

theorem Supplied.pick (s : Supplied xs get links fetch ps old (p::ys))
    (low : ∀q∈ps,p.1≤q.1) (late : ∀g∈old,p.1≤g.hi) : NamesAt xs p (pickName get fetch p ps old) := by
  have other (miss : p∉ps) :
      NamesAt xs p (hiddenName fetch p old) := by
    obtain ⟨h,m,hit⟩ := (s.source _ List.mem_cons_self).resolve_left miss
    obtain ⟨inside,read⟩ := s.jump _ m _ hit
    cases old with
    | nil => cases m
    | cons g gs =>
      rcases List.mem_cons.mp m with rfl|tail
      · exact read
      exact ((List.pairwise_cons.mp s.extents).1 _ tail).not_ge (inside.1.trans (late _ List.mem_cons_self)) |>.elim
  cases ps with
  | nil => exact other (by simp)
  | cons q qs =>
    by_cases eq : p=q
    · subst q
      simpa [pickName] using s.earlier _ List.mem_cons_self
    have miss : p∉q::qs := by
      intro m
      have later := (List.pairwise_cons.mp s.rows).1 _ ((List.mem_cons.mp m).resolve_left eq)
      exact later.not_ge (low _ List.mem_cons_self)
    simpa [pickName,eq] using other miss


theorem Supplied.advance (s : Supplied xs get links fetch ps old (p::ys))
    (sorted : Sorted (p::ys)) :
    let us := (skipRows p ps).rest
    let gs := (skipCuts p old).rest
    NamesAt xs p (pickName get fetch p us gs) ∧ Supplied xs get links fetch us gs ys := by
  have first := (readWhile_spec (fun q : Point => decide (q.1<p.1)) ps s.rows
    (fun _ _ lt h => decide_eq_true (lt.trans (of_decide_eq_true h)))).2
  have last := (readWhile_spec (fun g : CutGuard => decide (g.hi<p.1)) old s.extents
    (fun _ v lt h => decide_eq_true ((lt.trans_le v.width).trans (of_decide_eq_true h)))).2
  let us := (skipRows p ps).rest
  let gs := (skipCuts p old).rest
  change us=_ at first
  change gs=_ at last
  have row (q) : q∈us ↔ q∈ps ∧ p.1≤q.1 := by simp [first]
  have guard (g) : g∈gs ↔ g∈old ∧ p.1≤g.hi := by simp [last]
  have next : Supplied xs get links fetch us gs (p::ys) := by
    refine ⟨first ▸ s.rows.filter _,last ▸ s.extents.filter _,
      fun q m => s.earlier q ((row q).mp m).1,fun g m => s.jump g ((guard g).mp m).1,?_⟩
    intro q m
    have le : p.1≤q.1 := by
      rcases List.mem_cons.mp m with rfl|tail
      · exact le_rfl
      exact ((List.pairwise_cons.mp sorted).1 _ tail).le
    rcases s.source _ m with mem|⟨g,mg,hit⟩
    · exact Or.inl ((row q).mpr ⟨mem,le⟩)
    exact Or.inr ⟨g,(guard g).mpr ⟨mg,le.trans (s.jump _ mg _ hit).1.2⟩,hit⟩
  exact ⟨next.pick (fun q m => ((row q).mp m).2) (fun g m => ((guard g).mp m).2),
    {next with source := fun q m => next.source q (List.mem_cons_of_mem p m)}⟩

theorem Supplied.transfer (s : Supplied xs get links fetch ps old ys) (sorted : Sorted ys) :
    List.Forall₂ (NamesAt xs) ys (ClipAccess.transfer get fetch ps old ys).ret := by
  induction ys generalizing ps old with
  | nil => simp [ClipAccess.transfer]
  | cons p ys ih =>
    obtain ⟨tag,rest⟩ := s.advance sorted
    simp only [ClipAccess.transfer,TimeM.ret_bind,TimeM.ret_pure]
    exact .cons tag (ih rest sorted.tail)

end ClipAccess

end DCH.Merger.Physical.PaperReplace
