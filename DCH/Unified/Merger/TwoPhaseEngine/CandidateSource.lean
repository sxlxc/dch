module
public import DCH.Unified.Merger.TwoPhaseEngine.CandidateFrame
public import DCH.Unified.Merger.TwoPhaseEngine.CandidateLayout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Second
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp Overlay CertRefine Fusion Refine Archive
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable T}
  {block : HeldSegment S H tab} {b : Bool} {τ : Params} {base : Heap} {x : Data}
  {z : SiteData} {zs : List SiteData} {s : State}

theorem candidate_source (stack : Pushed (!b) base .nil s.heap (zs ++ [z]))
    (pos : s.reg (port 0) = .ptr z.addr) (zero : saved s (arg 9) = .nil)
    (flags : saved s (arg 1) = z.flags ∧ saved s (arg 4) = {z with closed := false}.flags)
    (model : CandidateModels (!b) τ block z) (lt : block.a.point.1 < block.b.point.1)
    {lane : List Loc} (valid : lane = x.lane b ∨ z.inner = [])
    (reads : Access.Reads base lane z)
    (inner : ∀ v ∈ z.inner, ∃ i j, ShadowNeighbors lane v (some i) (some j))
    (nd : z.ids.Nodup)
    (lines : ∀ l, l ∈ z.lo.line ∨ l ∈ z.hi.line → base.lookup l.addr = some (lineRow l)) :
    let j := initialJob block z
    Nonempty (PayloadQuery j.state j.a j.d) ∧ ∃ w g n, Source x b τ s j w g n := by
  intro j
  obtain ⟨rows,pts⟩ := job_rows model lt.le
  obtain ⟨v,_,pop⟩ := pop_candidate stack pos
  have diff : z.lo.addr ≠ z.hi.addr := by
    have first := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
      (List.nodup_append.mp nd).1).1).1).1
    exact fun eq => (List.nodup_cons.mp (List.nodup_cons.mp first).2).1 (by simp [eq])
  obtain ⟨g,frame,inc,tail,ls,rs,paths⟩ := candidate_frame stack pos flags reads diff pop
  have tree := stack.rows.1 z (by simp)
  have work : Worklist s.heap (z :: zs.reverse) := by
    simpa using stack.rows.2 [] (by simp [Worklist]) rfl
  obtain ⟨⟨_,_,_,_,a,d,_,lo,hi⟩,_⟩ := work
  obtain ⟨_,_,heap,_⟩ := pushed_last stack
  refine ⟨⟨PayloadQuery.fresh rows⟩,_,g,_,pos,zero,tail,⟨lt,by simp [j,initialJob]⟩,rows,pts,
    model.1,model.2.1,nd,tree.plain,fun l m => inc _ _ (lines l m),equality_oriented model,
    .nil,.nil,bracketL z.lo,bracketR z.hi,a,d,lane,ls,rs,clearColors _,?_,lo,hi,?_,
    equality_bits (block:=block) tree pts,fresh_shrinks tree.tree _,
    equality_oracle model frame.reads inner,paths,inner,valid,rfl⟩
  · rw [heap];exact Finmap.lookup_insert _
  intro u other
  have bank : saved u = saved v := other.bank.trans pop.bank.symm
  have hp : u.heap = v.heap := other.heap.trans pop.heap.symm
  exact ⟨bank ▸ frame.cur,bank ▸ frame.closed,bank ▸ frame.opened,bank ▸ frame.zero,
    bank ▸ frame.tail,hp ▸ frame.split,frame.detached,frame.head,frame.reads,frame.tree⟩

end DCH.Unified.Merger.TwoPhaseEngine.Second
