module
public import DCH.Unified.Merger.TwoPhaseEngine.SecondSlice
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

theorem node (live : Direct.Live x f side) {v : Loc} (m : v ∈ x.lane side) :
    ∃ row, f.lookup v.addr = some row ∧ row 5 = .ptr v.node := by
  obtain ⟨g,ln,loc⟩ := live.base
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp m
  obtain ⟨_,_,_,_,_,_,lk⟩ := ln.cells i hi
  rw [eq] at lk
  obtain ⟨w,rd⟩ := loc v m _ lk
  exact ⟨_,rd,rfl⟩

theorem bounds (chain : lane.map (Loc.eval τ) = UpperChain T)
    (model : CandidateModels side τ block z)
    (lo : z.lo.vertex ∈ lane) (hi : z.hi.vertex ∈ lane) :
    after (beyond τ lane block.a.point.1) = .ptr z.lo.vertex.node ∧
    ∃ pre post, lane = pre ++ z.hi.vertex :: post ∧ beyond τ lane block.b.point.1 = post := by
  have vert (v) (m : v ∈ lane) : v.eval τ ∈ upperVertices T :=
    mem_upperChain.mp (chain ▸ List.mem_map_of_mem (f:=Loc.eval τ) m)
  have ord := upperChain_increasing T
  rw [←chain,List.pairwise_map] at ord
  have left : z.lo.vertex.eval τ = block.a.r := model.1.2.1
  have right : z.hi.vertex.eval τ = block.b.l := model.2.1.2.1
  constructor
  · obtain ⟨pre,post,eq⟩ := List.append_of_mem lo
    have cut := List.pairwise_append.mp (eq ▸ ord : (pre ++ z.lo.vertex :: post).Pairwise
      (fun a b => (a.eval τ).1 < (b.eval τ).1))
    have empty : beyond τ pre block.a.point.1 = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v m gt
      have lt := cut.2.2 _ m _ List.mem_cons_self
      rw [left] at lt
      exact lt.not_ge (block.a.edge.2.2.2 _ (vert v (by simp [eq,m]))
        (block.a.column.1.trans (of_decide_eq_true gt)))
    unfold beyond at *
    rw [eq,List.filter_append,empty,List.nil_append,List.filter_cons,ite_eq_left
      (decide_eq_true (left.symm ▸ block.a.column.2))]
    rfl
  obtain ⟨pre,post,eq⟩ := List.append_of_mem hi
  rw [eq,List.pairwise_append,List.pairwise_cons] at ord
  have low : (z.hi.vertex.eval τ).1 < block.b.point.1 := right.symm ▸ block.b.column.1
  have empty : beyond τ pre block.b.point.1 = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v m gt
    exact (ord.2.2 _ m _ List.mem_cons_self).trans low |>.asymm (of_decide_eq_true gt)
  refine ⟨pre,post,eq,?_⟩
  unfold beyond at *
  rw [eq,List.filter_append,empty,List.nil_append,List.filter_cons,ite_eq_right
    (by simp [low.not_gt])]
  apply List.filter_eq_self.mpr
  intro v m
  have high := ord.2.1.1 v m
  rw [right] at high
  exact decide_eq_true (block.b.column.2.trans_le
    (block.b.edge.2.2.2 _ (vert v (by simp [eq,m])) high))

end Second

end DCH.Unified.Merger.TwoPhaseEngine
