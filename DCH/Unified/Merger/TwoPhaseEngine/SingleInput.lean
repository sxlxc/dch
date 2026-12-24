module
public import DCH.Unified.Merger.TwoPhaseEngine.Stage2Input
public import DCH.Unified.Merger.TwoPhaseEngine.InitialScan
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

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f}

open CutList RetireQueue DCH.Unified.JoinDelete

theorem singleton_no_cuts (scan : deleted D r u p f s)
    (fixed : ∀ d, Chords scan.x d) : ∀ d, scan.data.cuts d = [] := by
  obtain ⟨τ,shape,pad,⟨a⟩⟩ := ((singleShape (single_legal p).1 rfl (p:=p) rfl).and
    ((TieBookWrapper.padded (single_legal p).1 ∅).and (slab_exists scan))).exists
  obtain ⟨_,graph,_⟩ := a.closed
  have none (d) : scan.x.cuts d = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro c mc
    have dir := a.cert.directions d
    obtain ⟨k,ev,mk⟩ := cut_eval dir mc
    obtain ⟨_,_,l,r⟩ := cut_vertices graph dir pad.legal (fixed d) mc ev
    exact shape.noCut pad.legal l r (dir.active _ mk).1 (dir.active _ mk).2
  intro d
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c mc
  have sub : c.addr ∈ (scan.x.cuts false ++ scan.x.cuts true).flatMap Cut.ids :=
    cut_subset scan.scan.edit.edit.edit d
      (List.mem_flatMap.mpr ⟨_,mc,List.mem_cons_self⟩)
  simp [none] at sub

theorem stage2Input_exists (p : Point) :
    ∃ D r u f s, ∃ scan : deleted D r u p f s, ∀ᶠ τ in levels,
      ∃ e : Stage2Input τ (ofScan scan), ∃ z ∈ stream true e.rows, z.addr ∈ e.owned ∧ z.addr ∉ e.frame := by
  obtain ⟨D,r,u,f,s,scan,fixed⟩ := initial_scan p
  refine ⟨D,r,u,f,s,scan,?_⟩
  filter_upwards [unifiedInput_exists scan, padding_alternates (single_delete p)
    (tail:=[]) rfl] with τ input alt
  obtain ⟨e⟩ := input
  obtain ⟨g,z,edge,gate,top,mem,arc⟩ := alt.witness
  have pos := (forced (A:=painted τ (single p) ∅) e.fr rfl rfl e.old edge gate top mem arc).1
  rw [←e.count] at pos
  obtain ⟨y,m⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
  have n := (collect e.rows).symm.subset (List.mem_append_right _ m)
  have here : y.addr ∈ e.owned := by
    rw [←Finmap.mem_keys,e.keys,List.mem_toFinset]
    exact e.toSlab.subIds (List.mem_map_of_mem n)
  obtain ⟨core,dir,_,sp,sep,_⟩ := e.outside.caller
  have caller : Split e.frame (core ∪ dir) f := by
    rw [sp.eq,←Finmap.union_assoc]
    exact ⟨rfl,rows_disjoint_union_left.mpr ⟨(rows_disjoint_union_right.mp sp.sep).2,sep⟩⟩
  refine ⟨⟨e.work,_,caller,?_,fun d => ⟨(e.outside.lanes d).1,
    (e.outside.lanes d).2.1,fun v m => .of ((e.outside.lanes d).2.2 _ m)⟩,?_,e.contiguous⟩,y,m,here,e.split.sep _ here⟩
  · intro d c mc
    rw [singleton_no_cuts scan fixed d] at mc
    contradiction
  intro i hi
  change saved e.state _ = _
  rw [e.bank,Emit.source,SearchBounds.read,←scan.scan.kept.saved,←SearchBounds.read]
  exact scan.handoff.blank i hi

end DCH.Unified.Merger.TwoPhaseEngine
