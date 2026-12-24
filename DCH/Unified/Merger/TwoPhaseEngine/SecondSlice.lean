module
public import DCH.Unified.Merger.TwoPhaseEngine.PreparePatch
public import DCH.Unified.Merger.TwoPhaseEngine.Coalesce
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


open Set TaggedLane ColumnRay Fusion
namespace Second
variable {S T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable T}
    {block : HeldSegment S H tab} {τ : Params} {z : SiteData} {side : Bool}
    {x : Data} {f : Heap} {lane : List Loc}

def beyond (τ : Params) (lane : List Loc) (x : ℝ) :=
  lane.filter (fun v => decide (x < (v.eval τ).1))

private theorem cut (ord : lane.Pairwise (Scan.Before τ)) (x : ℝ) :
    lane = lane.filter (fun v => decide ((v.eval τ).1 ≤ x)) ++ beyond τ lane x := by
  induction lane with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨gt,ord⟩ := List.pairwise_cons.mp ord
    rcases le_or_gt (z.eval τ).1 x with le|lt
    · simpa [beyond,le,le.not_gt] using congrArg (z :: ·) (ih ord)
    have off : zs.filter (fun v => decide ((v.eval τ).1 ≤ x)) = [] :=
      List.filter_eq_nil_iff.mpr fun y m k => (lt.trans (gt y m)).not_ge (of_decide_eq_true k)
    have eq := ih ord
    rw [off,List.nil_append] at eq
    simpa [beyond,lt,lt.not_ge,off] using congrArg (z :: ·) eq

theorem interval (chain : lane.map (Loc.eval τ) = UpperChain T) (block : HeldSegment S H tab) :
    ∃ pre vs post, lane = pre ++ vs ++ post ∧
      vs ++ post = beyond τ lane block.a.point.1 ∧ post = beyond τ lane block.b.point.1 ∧
      vs.map (Loc.eval τ) = (UpperChain T).filter (fun p =>
        decide (p.1 ∈ Ioo block.a.point.1 block.b.point.1)) ∧
      vs.length = openColumns (UpperChain T) block.a.point.1 block.b.point.1 := by
  have ord := upperChain_increasing T
  rw [←chain,List.pairwise_map] at ord
  let a := block.a.point.1
  let b := block.b.point.1
  have ab : a ≤ b := block.cells.order
  let vs := (beyond τ lane a).filter (fun v => decide ((v.eval τ).1 ≤ b))
  have endEq : beyond τ (beyond τ lane a) b = beyond τ lane b := by
    rw [beyond,beyond,beyond,List.filter_filter]
    apply List.filter_congr
    intro z _
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨And.left,fun h => ⟨h,ab.trans_lt h⟩⟩
  have mid : beyond τ lane a = vs ++ beyond τ lane b :=
    (cut (ord.filter _) b).trans (congrArg (vs ++ ·) endEq)
  have view : vs.map (Loc.eval τ) = (UpperChain T).filter (fun p => decide (p.1 ∈ Ioo a b)) := by
    rw [←chain,List.filter_map]
    unfold vs beyond
    rw [List.filter_filter]
    congr 1
    apply List.filter_congr
    intro v m
    have vert := mem_upperChain.mp (chain ▸ List.mem_map_of_mem (f:=Loc.eval τ) m)
    simp [Bool.and_comm,mem_Ioo,le_iff_lt_or_eq,block.b.no_vertex vert,b]
  exact ⟨_,vs,_,by rw [List.append_assoc,←mid];exact cut ord a,mid.symm,rfl,view,
    by rw [openColumns,List.countP_eq_length_filter,←view,List.length_map]⟩

end Second

end DCH.Unified.Merger.TwoPhaseEngine
