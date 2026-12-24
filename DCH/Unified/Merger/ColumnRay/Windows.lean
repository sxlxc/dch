module
public import DCH.Unified.Merger.ColumnRay.Lifetime
public import DCH.Merger.PacketColumns
public import DCH.Merger.ReverseBufferRead
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical

variable {s : StoreCol} {x : Data} {b : Bool} {pre vs post : List Loc}
  {V T : Finset Point} {v : SpliceView}

theorem buildPatch_runs (live : Direct.Live x s.heap b)
    (eq : x.lane b = pre ++ vs ++ post) (ptr : (low s).reg 31 = Direct.first (vs ++ post))
    (stop : (low s).reg 30 = Direct.first post) (edit : v.Valid V T)
    (view : vs.map (fun a => a.point.pt) = v.patch) :
    Built s vs v.patch.length := by
  have ord := edit.patch_sorted
  rw [← view,List.pairwise_map] at ord
  rw [← view,List.length_map]
  exact buildColumnTreeRoutine_runs live eq ptr stop (List.pairwise_map.mpr ord)

theorem buildOpenColumns_runs {lo hi : ℝ} (live : Direct.Live x s.heap b)
    (eq : x.lane b = pre ++ vs ++ post) (ptr : (low s).reg 31 = Direct.first (vs ++ post))
    (stop : (low s).reg 30 = Direct.first post)
    (view : vs.map (fun a => a.point.pt) =
      (UpperChain T).filter (fun p => decide (p.1 ∈ Set.Ioo lo hi))) :
    Built s vs (openColumns (UpperChain T) lo hi) := by
  have ord := (upperChain_increasing T).filter (fun p => decide (p.1 ∈ Set.Ioo lo hi))
  rw [← view,List.pairwise_map] at ord
  rw [openColumns,List.countP_eq_length_filter,← view,List.length_map]
  exact buildColumnTreeRoutine_runs live eq ptr stop (List.pairwise_map.mpr ord)

end DCH.Unified.Merger.ColumnRay
