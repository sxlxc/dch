module
public import DCH.Unified.Merger.PhysMergerFinal.LostCrossing
import Mathlib.Tactic

/-! A concrete legal call to the preparation routine reaches a queue
with a lost crossing. Both outward pointers are already installed. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

private theorem ready_single (p : Point) :
    ∃ (d : Directory) (r k : ℕ) (u : Name) (h f : Heap) (s : CursorMem),
      Ready d r (single p) ∅ u k h ∧ Split s.heap h f ∧
      s.reg (cursorArg 0) = .ptr (u p) ∧ s.reg (cursorArg 9) = .ptr r ∧
      DirStored10 d f (single p).points ∧ Supplied d f (s.reg (cursorArg 1)) false [] := by
  let d : Directory := ⟨fun _ => 0,fun _ => 0,fun _ => none⟩
  let base : Row := fun i => if i.val = 0 then .scalar p.1 else .scalar p.2
  let pkt : Row := fun i => if i.val = 0 then .ptr 0 else .nil
  let f := ((∅ : Heap).insert 1 pkt).insert 0 base
  let start : CursorMem := ⟨fun i => if i.val = 1 then .ptr 1 else .nil,f⟩
  have ds : DirStored10 d f (single p).points := by
    rw [show (single p).points = {p} by simp [PhysMergerStep.single,Inputs.points]]
    refine ⟨?_,by simp⟩
    intro q m
    rw [Finset.mem_singleton.mp m]
    exact ⟨base,Finmap.lookup_insert _,rfl,rfl⟩
  have read : f.lookup 1 = some pkt := by
    unfold f
    rw [Finmap.lookup_insert_of_ne _ (by decide : (1:ℕ) ≠ 0),Finmap.lookup_insert]
  obtain ⟨_,r,u,k,h,_,_,_,rep,out,_⟩ := createReady_runs cursorRoom le_rfl d (single p)
    start f [] [1] (single_legal p).1 rfl ds rfl ⟨rfl,pkt,read,rfl,rfl⟩ (by simp) (by simp)
  obtain ⟨_,_,_,sep,_⟩ := out.parts
  let s : CursorMem := ⟨fun i => if i.val = 0 then .ptr (u p) else
    if i.val = 9 then .ptr r else .nil,h ∪ f⟩
  refine ⟨d,r,k,u,h,f,s,rep,⟨rfl,sep⟩,rfl,rfl,ds,?_⟩
  exact fun _ => ⟨[],rfl,by simp [DirStored10]⟩

/-- On an actual ready input, the stationary precondition for initial
jobs fails for any choice of new cuts, even after writing the cursors. -/
theorem single_queue_obstruction (p : Point) :
    ∃ (d : Directory) (r k : ℕ) (u : Name) (h f : Heap) (s t : CursorMem) (out : Memory),
      ∃ w : Work r (single p) ⟨[],[]⟩ ∅ ∅ u true false p [] h f s.base out,
      ∃ a : Enclosed w t,
        Ready d r (single p) ∅ u k h ∧ Split s.heap h f ∧
        s.reg (cursorArg 0) = .ptr (u p) ∧ s.reg (cursorArg 9) = .ptr r ∧
        DirStored10 d f (single p).points ∧ Supplied d f (s.reg (cursorArg 1)) false [] ∧
        (prepare false true).Runs s t (fullRate * (1 + ([] : List Point).length))
          (space * (volume (single p) + ([] : List Point).length) + f.keys.card) ∧
        ∀ᶠ τ in levels,
          let S := (painted τ ⟨[],[]⟩ ∅).left.toFinset
          let T := (painted τ ⟨[],[]⟩ ∅).right.toFinset
          ∃ z ∈ stream false w.hist,
            field t.heap z.addr 7 = .ptr a.left.addr ∧ field t.heap z.addr 8 = .ptr a.right.addr ∧
            ∀ H, ¬ ∃ j : Refine.Job S T H, j.z = z ∧ Refine.Pending w.data false τ j := by
  obtain ⟨d,r,k,u,h,f,s,rep,sp,ptr,top,dir,pkt⟩ := ready_single p
  obtain ⟨t,run,_,out,w,⟨a⟩⟩ := prepare_runs (s:=s) rep (single_delete p)
    sp ptr top (by simpa using dir) pkt
  refine ⟨d,r,k,u,h,f,s,t,out,w,a,rep,sp,ptr,top,dir,pkt,run,?_⟩
  filter_upwards [w.singleton_no_job] with τ found
  obtain ⟨z,mem,bad⟩ := found
  obtain ⟨l,r⟩ := a.writes.cursors w ((collect w.hist).symm.subset (List.mem_append_left _ mem))
  exact ⟨z,mem,l,r,bad⟩

end DCH.Unified.Merger.PhysMergerFinal.Start
