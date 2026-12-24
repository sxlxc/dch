module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.WestRelease
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Input
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open TwoPhaseEngine
namespace Excursion
open Cursor
variable {x y : Data} {d : Bool} {h : Heap} {v w a b : Loc} {c : Cut} {n : ℕ}
  {pre post mid raw : List Loc} {keep : Loc → Bool}

open DisjointCoreCreate Relabel
variable {l r : Tip.Register} {τ : Params} {k : Columns}
  {root : ℕ} {heap : Heap}

def startsHere (y : Data) (σ : Loc → Loc) (v : Loc) := decide (Enabled y (σ v))

theorem few (unique : ((x.lane d).map Loc.addr).Nodup) (l r : Tip.Register)
    (same : y.lane d = (x.lane d).map (loc (tags l r))) (graph : Graph y root heap) :
    Thin x d (startsHere y (loc (tags l r))) 5 := by
  apply thin (n:=2)
  apply exceptions unique
  rintro u v ⟨left,right,split⟩ eq ne
  let σ := loc (tags l r)
  have p : y.lane d = (left.map σ ++ [σ u]) ++ σ v :: right.map σ := by
    simp [same,split,σ]
  apply decide_eq_false (p:=Enabled y (σ v))
  rw [SpineCore.enabled_iff graph p]
  rintro (hit|⟨w,hw,hne⟩)
  · exact ne hit
  have h : σ u = w := by simpa [List.getLast?_append] using hw
  exact hne (h ▸ eq)

theorem begin_at {z : SiteData} {zs : List SiteData}
    (p : Physical x h d) (mv : v ∈ x.lane d) (mw : w ∈ x.lane d)
    (unique : ((x.lane d).map Loc.addr).Nodup)
    (ord : (x.lane d).Pairwise (fun u v => (u.eval τ).1 < (v.eval τ).1))
    (same : y.lane d = (x.lane d).map (loc (tags l r))) (graph : Graph y root heap)
    {n : ℕ} (safe : ¬scalarTag h v.addr) (len : n ≤ 100)
    (go : Walk h false n v w) (lo : (w.eval τ).1 ≤ k.lo z)
    (hi : k.lo z ≤ (v.eval τ).1) :
    Selective.Start y τ k d (z::zs) (.ptr w.addr) := by
  let σ := loc (tags l r)
  obtain ⟨left,more,split,small⟩ := length_below p mv mw unique ord (few unique l r same graph) safe go hi
  intro u mem _
  have eq : u = z := Option.some.inj (show some z = some u from mem).symm
  subst u
  refine ⟨left.map σ,(w::more).map σ,?_,rfl,?_,?_⟩
  · rw [same,split,List.map_append]
  · intro z mz _
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mz
    rw [split] at ord
    exact ((List.pairwise_append.mp ord).2.2 q mq w List.mem_cons_self).trans_le lo
  · have fact {u : Loc} : (decide (Enabled y (σ u) ∧ ((σ u).eval τ).1 < k.lo z)) =
        (startsHere y σ u && decide ((u.eval τ).1 < k.lo z)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,startsHere,decide_eq_true_eq]
      rfl
    unfold Selective.below
    rw [List.filter_map,List.length_map]
    simp only [Function.comp_def,fact]
    exact small.trans (by omega)

end Excursion

end DCH.Unified.Merger.PhysMergerFinal.Finish
