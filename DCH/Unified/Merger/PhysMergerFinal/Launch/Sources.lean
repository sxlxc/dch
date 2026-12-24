module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Region
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Source
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.FateGuards
import Mathlib.Tactic

/-! After the directed cuts, every surviving descriptor is either an equality or the original descriptor of an uninverted endpoint. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}

open Probe (TableWidth TableMem Count pos)
open FrontWire (Source Load)
variable {i : Fin 24} {r d : Report} {rows : List SiteData}
open Refresh (Fate Prepared Working Processed Preserved Active)
open CutList (ClosedSite)
variable {a : Enclosed w t} {post pre prev next : List SiteData}
  {g g' : Heap} {n : ℕ} {y : SiteData} {v : State}

private theorem reverse_polarity (w : Work root I J K G u b flip p xs h f src out)
    (rev : y ∈ stream true w.hist) : y.polarity = b := by
  obtain ⟨_,e,_,_,_,_,_,order,_⟩ := w.ordered.exists
  rw [order.reverse] at rev
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp rev
  exact (e.toSlab.archive mq).2.2

private theorem matches_site (pay : StampedAt a g y) : Seek.Matches b y := by
  have flags := pay.flags
  cases cl : y.closed
  · left
    rw [SiteData.flags,cl]
    exact congrArg Prod.snd flags
  right
  rw [SiteData.flags,cl]
  exact congrArg Prod.fst flags

private theorem terminal (res : Fate w z (some y)) (mem : z ∈ stream false w.hist) :
    ∀ back, (boundary y back).kind = .equality ∨
      ∃ z ∈ stream false w.hist, boundary y back = boundary z back ∧ Refresh.Clear w z back := by
  intro d
  cases res with
  | same low high =>
    exact .inr ⟨_,mem,rfl,by cases d <;> [exact low;exact high]⟩
  | @single _ back _ _ near far done _ =>
    by_cases same : d = back
    · subst d
      obtain ⟨_,ready,_,_,_,_,_,_,order,_⟩ := (done.current.and w.ordered).exists
      obtain ⟨i,j,_,_,_,lo,hi,_⟩ := order.stationary_band mem
      obtain ⟨_,_,_,_,_,desc,_⟩ := ready i j lo hi
      exact .inl desc.1
    have e : d = !back := by cases d <;> cases back <;> first | rfl | contradiction
    rw [e]
    exact .inr ⟨_,mem,done.other,far⟩
  | both _ _ done =>
    have h := done.kinds mem
    cases d <;> [exact .inl h.1;exact .inl h.2]

theorem Trail.sources (done : Trail a g prev post) : ∀ y ∈ post, Fixed.Source a g y := by
  induction done with
  | empty => simp
  | @reverse z _ _ mem _ site _ ih =>
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · have pol := reverse_polarity w mem
      have no : y.polarity ≠ !b := by rw [pol];simp
      exact ⟨⟨Seek.polarity,fun bad => (no bad).elim⟩,fun _ => ⟨pol,site⟩,fun bad => (no bad).elim⟩
    exact ih _ m
  | @forward z o _ _ mem fate pay _ _ ih =>
    intro y m
    rcases List.mem_append.mp m with here|m
    · have src := pay y (Option.mem_toList.mp here)
      have same : o = some y := Option.mem_toList.mp here
      subst o
      have pol := Refresh.polarity src
      refine ⟨⟨Seek.polarity,fun _ => matches_site src⟩,?_,fun _ => ⟨src,terminal fate mem⟩⟩
      intro rev
      have bad := pol.symm.trans (reverse_polarity w rev)
      exact ((Bool.not_eq_self b).mp bad).elim
    exact ih _ m

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
