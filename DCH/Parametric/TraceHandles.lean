module

public import DCH.Parametric.CarryHandles
import Mathlib.Tactic

/-! Canonical ticket separation for every publication in a mixed history, including the interior window changed by a deletion. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic Tournament ChainTree IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {V : Type} {E : ℕ→ℕ}

theorem erase_fresh {σ ops rep φ C H D j} {hs : Merger.Spec (σ:=σ) ops rep φ C} {A : Instance H D}
    (hp : VerticalHeap V E) (point : ℕ→Point) (tag : Point→ℕ) (s : Dynamic hs A hp point tag j)
    (i : Address) (c : Cell (epochHeight j)) (lookup : s.outer.epoch.head.directory.cells i=some c)
    (alive : c.live=true) (big : 256≤j) (mon : Monotone D) :
    let z := s.outer.erase i c lookup alive big mon
    FreshTrace hp point tag j s.index (z.data.calls tag) := by
  let f := s.outer
  let z := f.erase i c lookup alive big mon
  let vs := f.store.views f.valid
  let ws := z.after.store.views z.after.valid
  let cur := f.store.view f.valid c.slot
  let fresh := z.after.store.view z.after.valid c.slot
  obtain ⟨frame,pre,post,_,_,changes⟩ := erase_stages f i c lookup alive big mon
  change EraseWindow cur fresh z.data.patch at changes
  have decode (q) (hit : q∈covered ws) : point (tag q)=q := by
    rw [frame_covered,z.geometry] at hit
    exact s.tickets _ (Finset.mem_of_mem_erase hit)
  change FreshTrace hp point tag j s.index (z.data.calls tag)
  cases key : z.data.patch with
  | none =>
    simp only [Removed.calls,key]
    exact ⟨trivial,trivial⟩
  | some pat =>
    rw [key] at changes
    cases changes with
    | visible pat l r before after_ =>
      let old := patchOld pat
      let born := patchNew pat
      let outside := payloads frame++l++r
      have prev := window_perm vs cur frame pre l r old before
      have now := window_perm ws fresh frame post l r born after_
      have ready := window_fresh s.staged (frame_separate z.after) decode outside old born prev now
      have names : reportHandles tag old=pat.retired.flatMap (fun c => c.points.map tag) := handles_reports ..
      rw [names] at ready
      simp only [Removed.calls,key]
      exact ⟨ready,trivial,trivial⟩

namespace Dynamic

variable {σ : Type} {ops : Merger.Operations σ} {rep : σ→Merger.Inputs→Merger.LocatorTable→Prop}
  {φ : σ→ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ}
  {hs : Merger.Spec ops rep φ C} {A : Instance H D} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}

theorem CostTrace.fresh {s : Dynamic hs A hp point tag j} {ps d cs w prim} (r : CostTrace s ps d cs w prim) :
    FreshTrace hp point tag j (Maintenance.start hp) cs := by
  induction r with
  | start => trivial
  | @add s ps d cs w b prev p big room fresh tk ih =>
    rw [fresh_append,prev.index]
    exact ⟨ih,insert_fresh hp point tag s p big room fresh tk⟩
  | @erase s ps d cs w b prev i c lookup live big mon ih =>
    rw [fresh_append,prev.index]
    exact ⟨ih,erase_fresh hp point tag s i c lookup live big mon⟩

end Dynamic

end DCH.Parametric.Outer.Catalog
