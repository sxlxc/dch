module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Shorten
import Mathlib.Tactic

/-! Moving a detected endpoint to the first marked vertex changes only
one owner, regardless of the number of raw vertices covered by the cut.
A second marked vertex is necessary and sufficient for effectiveness. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}

namespace Shorten
open Set DisjointCoreCreate.Bridge SpineCore.Init.Ends
variable {x : Data} {c : Cut} {l r v : Loc} {τ : Params} {A B : Inputs}


open CutList
variable {T : Finset Point} {k : Shortcut}

private theorem heights (ev : c.symbolic.evalOption τ = some k) :
    k.height (c.left.eval τ).1 = (c.left.eval τ).2 ∧
    k.height (c.right.eval τ).1 = (c.right.eval τ).2 := by
  unfold SymbolicCreate.SymShortcut.evalOption at ev
  split at ev
  · cases Option.some.inj ev
    exact ⟨leftHeight _,rightHeight _⟩
  contradiction

structure Adjusted (x : Data) (b east : Bool) (c : Cut) (v : Loc)
    (τ : Params) (T : Finset Point) (k j : Shortcut) : Prop where
  prior : c.symbolic.evalOption τ = some k
  fresh : (move east c v).symbolic.evalOption τ = some j
  raised : Raised T k j
  owners : ∀ y ∈ x.lane b, j.height (y.eval τ).1 < (y.eval τ).2 ↔
    y.shortcut = some c.addr ∧ y ≠ v
  active : j.effective T ↔ Place.More x b c v

theorem Place.adjust (a : Place x b east c l r v)
    (mc : c ∈ x.cuts b) (current : CurrentOwners τ x b)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T)
    (run : ∀ y ∈ x.lane b, y.shortcut = some c.addr ↔
      (y.eval τ).1 ∈ Ioo (l.eval τ).1 (r.eval τ).1) :
    ∃ k j, Adjusted x b east c v τ T k j := by
  obtain ⟨k,ev,lt⟩ := (current _ a.live _ mc).mp a.mark
  let j : Shortcut := ⟨(west east l v).eval τ,(right east r v).eval τ,a.ordered run⟩
  have fresh : (move east c v).symbolic.evalOption τ = some j := by
    simp only [Cut.symbolic,SymbolicCreate.SymShortcut.evalOption,a.ends.1,a.ends.2]
    split
    · rfl
    next bad => exact (bad (a.ordered run)).elim
  have vertex (y : Loc) (m : y ∈ x.lane b) : y.eval τ ∈ upperVertices T :=
    mem_upperChain.mp (chain ▸ List.mem_map_of_mem m)
  have raised : Raised T k j := by
    obtain ⟨left,high⟩ := heights ev
    cases east
    · have eq : l.point = c.left.point := a.fixed
      exact ⟨vertex _ a.bracket.left,vertex _ a.live,by
        change k.height (l.eval τ).1 ≤ (l.eval τ).2
        rw [Loc.eval,eq]
        exact left.le,lt.le⟩
    have eq : r.point = c.right.point := a.fixed
    exact ⟨vertex _ a.live,vertex _ a.bracket.right,lt.le,by
      change k.height (r.eval τ).1 ≤ (r.eval τ).2
      rw [Loc.eval,eq]
      exact high.le⟩
  have owns (y : Loc) (m : y ∈ x.lane b) :
      j.height (y.eval τ).1 < (y.eval τ).2 ↔ y.shortcut = some c.addr ∧ y ≠ v :=
    (strict_iff_inside raised.west raised.east (vertex y m)).trans (a.interval chain run y m)
  refine ⟨k,j,ev,fresh,raised,owns,?_⟩
  constructor
  · rintro ⟨y,my,above⟩
    rw [←mem_upperChain,←chain] at my
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp my
    exact ⟨q,mq,(owns _ mq).mp above⟩
  rintro ⟨y,my,live⟩
  exact ⟨_,vertex y my,(owns y my).mpr live⟩

theorem Place.adjusted (a : Place w.data b east c l r v) (mc : c ∈ w.data.cuts b)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels,
    let U := ((painted τ J G).side (!b)).toFinset
    let T := ((painted τ J G).side b).toFinset
    let H := w.data.family τ b
    ∃ k ∈ H, ∃ j, Adjusted w.data b east c v τ T k j ∧
      j.Local (upperClosure U) (upperClosure T) ∧
      (Place.More w.data b c v → StrictLocal j U T) ∧
      ((insert j (H.erase k) : Finset Shortcut) : Set Shortcut).PairwiseDisjoint
        (fun q => q.extent (upperClosure T)) := by
  filter_upwards [w.post.model.exact,a.bracket.run,TieBookWrapper.padded edit.pivot.2.2.2 G]
    with τ forecast order pad
  obtain ⟨geo,src,owners⟩ := forecast b
  obtain ⟨k,j,spec⟩ := a.adjust mc owners (src.trans (pad.legal.side_canonical b)) order.2
  have mk : k ∈ w.data.family τ b :=
    List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mc,spec.prior⟩)
  have old := (geo.active _ mk).2
  exact ⟨k,mk,j,spec,spec.raised.local_ old,fun more => spec.raised.strict old
    (spec.active.mpr more),spec.raised.separate geo.apart mk⟩

end Shorten
end DCH.Unified.Merger.PhysMergerFinal.Finish
