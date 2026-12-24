module
public import DCH.Unified.Merger.ColumnRay.PaddedBuild
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

open Set
variable {s : StoreCol} {v : SpliceView} {T V : Finset Point} {x : Data}
  {I : Inputs} {H : Finset Point} {b : Bool} {τ : Params}

private theorem cut {ps : List Point} (ord : ps.Pairwise (fun a b => a.1 < b.1))
    (P : Point → Prop) (down : ∀ a b : Point, a.1 < b.1 → P b → P a) :
    ps = ps.filter (fun z => decide (P z)) ++ ps.filter (fun z => decide (¬ P z)) := by
  induction ps with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨gt,ord⟩ := List.pairwise_cons.mp ord
    by_cases h : P z
    · simpa [h] using congrArg (z :: ·) (ih ord)
    have off : zs.filter (fun y => decide (P y)) = [] :=
      List.filter_eq_nil_iff.mpr fun y m k => h (down _ _ (gt y m) (of_decide_eq_true k))
    have eq := ih ord
    rw [off,List.nil_append] at eq
    simpa [h,off] using congrArg (z :: ·) eq

theorem paddedOpen_slice {lane : List Loc} {T : Finset Point}
    (path : lane.map (Loc.eval τ) = UpperChain T) (lo hi : ℝ) :
    ∃ pre vs post, lane = pre ++ vs ++ post ∧
      vs.map (Loc.eval τ) = (UpperChain T).filter (fun p => decide (p.1 ∈ Ioo lo hi)) ∧
      vs.length = openColumns (UpperChain T) lo hi := by
  let L := UpperChain T
  let lt := fun p : Point => decide (p.1 < hi)
  have ord := upperChain_increasing T
  have endCut := cut ord (fun p => p.1 < hi) (fun _ _ a b => a.trans b)
  have beginCut := cut (ord.filter lt) (fun p => p.1 ≤ lo) (fun _ _ a b => a.le.trans b)
  obtain ⟨front,post,eq,points,_⟩ := List.map_eq_append_iff.mp (path.trans endCut)
  obtain ⟨pre,vs,rfl,_,mid⟩ := List.map_eq_append_iff.mp (points.trans beginCut)
  have view : vs.map (Loc.eval τ) = L.filter (fun p => decide (p.1 ∈ Ioo lo hi)) := by
    rw [mid,List.filter_filter]
    apply List.filter_congr
    intro z _
    simp [lt,Set.mem_Ioo]
  exact ⟨pre,vs,post,eq,view,by rw [openColumns,List.countP_eq_length_filter,←view,List.length_map]⟩

def paddedStart (s : StoreCol) (vs post : List Loc) :=
  (s.put (port 31) (Direct.first (vs++post))).put (port 30) (Direct.first post)

theorem paddedSlice_runs (legal : I.Legal) (src : (x.lane b).map Loc.point = source I H b)
    (live : Direct.Live x s.heap b) {pre vs post} (eq : x.lane b = pre ++ vs ++ post) :
    PaddedBuilt (paddedStart s vs post) vs vs.length := by
  apply buildPaddedRoutine_runs (s:=paddedStart s vs post) legal src live eq
  · rw [Fusion.reg_low];simp [paddedStart,Store.put,Fusion.ports (i:=31) (j:=30) (by decide)]
  rw [Fusion.reg_low];simp [paddedStart,Store.put]

theorem buildPaddedPatch (legal : I.Legal) (src : (x.lane b).map Loc.point = source I H b)
    (live : Direct.Live x s.heap b) (path : (x.lane b).map (Loc.eval τ) = UpperChain T)
    (edit : v.Valid V T) :
    ∃ pre vs post, x.lane b = pre ++ vs ++ post ∧ vs.map (Loc.eval τ) = v.patch ∧
      PaddedBuilt (paddedStart s vs post) vs v.patch.length := by
  obtain ⟨front,post,eq,points,_⟩ := List.map_eq_append_iff.mp (path.trans edit.new_patch)
  obtain ⟨pre,vs,rfl,_,view⟩ := List.map_eq_append_iff.mp points
  exact ⟨_,_,_,eq,view,by rw [←view,List.length_map];exact paddedSlice_runs legal src live eq⟩

theorem buildPaddedOpenColumns (legal : I.Legal) (src : (x.lane b).map Loc.point = source I H b)
    (live : Direct.Live x s.heap b) (path : (x.lane b).map (Loc.eval τ) = UpperChain T)
    (lo hi : ℝ) :
    ∃ pre vs post, x.lane b = pre ++ vs ++ post ∧
      vs.map (Loc.eval τ) = (UpperChain T).filter (fun p => decide (p.1 ∈ Ioo lo hi)) ∧
      PaddedBuilt (paddedStart s vs post) vs (openColumns (UpperChain T) lo hi) := by
  obtain ⟨pre,vs,post,eq,view,len⟩ := paddedOpen_slice path lo hi
  exact ⟨_,_,_,eq,view,by rw [←len];exact paddedSlice_runs legal src live eq⟩

end DCH.Unified.Merger.ColumnRay
