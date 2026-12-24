module
public import DCH.Unified.Merger.TwoPhaseEngine.CellLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open Refine MergerCharges
variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
  {x : Data} {sd : Bool} {τ : Params} {s t : State} {limit fuel : ℕ}
  {P : Context S T H} {base : Heap} {js : List (Refine.Job S T H)}

structure ClosedFeed (base : Heap) (t : State) (ys : List SiteData) : Prop where
  cursor : t.reg (port 0) = .nil
  empty : saved t (arg 9) = .nil
  head : saved t (arg 3) = front (ys.map SiteData.addr)
  stack : Refine.StackRows t.heap ys
  distinct : (ys.flatMap SiteData.ids).Nodup
  rows : ∃ out, Split t.heap out base ∧ out.keys = (ys.flatMap SiteData.ids).toFinset ∧
    ∀ z ∈ ys, Clean out z

theorem Refine.Layout.close {ys : List SiteData}
    (h : Refine.Layout (S:=S) (T:=T) (H:=H) base t [] ys) :
    ClosedFeed base t ys := by
  obtain ⟨⟨out,split,keys⟩,nd,clean,_,cur,zero,hd,links⟩ := h
  simp only [footprint,List.map_nil,List.nil_append] at keys nd
  refine ⟨cur,zero,hd,links,nd,out,split,keys,?_⟩
  intro z mem
  apply (clean z mem).move
  intro i m
  have hit : i ∈ out := Finmap.mem_keys.mp (by
    rw [keys];exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,mem,m⟩))
  rw [split.eq,Finmap.lookup_union_left hit]

/-- Drain an arbitrary list of strictly ordered normal jobs. The stack is
stored in header field nine. The ray bank is shared by every iteration. -/
theorem refineCell_runs (ok : Stable W x sd τ base limit P)
    (pre : P s js [] fuel) (a : Scratch) :
    ∃ t b ys es k ops, refineCellRoutine.Runs (packed s a) (packed t b) k limit ∧
      SweepAudit refineCellRoutine (packed s a) (packed t b) k limit ∧
      Fixed s t ∧ ClosedFeed base t ys ∧ Forest W τ js ys es ∧
      TreeBill.Trace (archiveReserve (js.map Refine.Job.z)) (archiveReserve ys) ops ∧
      (∀ op ∈ ops, op.2 = opFee) ∧ ops.length = js.length + 2*es.length ∧
      k ≤ (ops.map Prod.fst).sum + fixedCost*ops.length + C_slice*fuel + 1 := by
  obtain ⟨t,b,ys,es,k,ops,rest,loop,fixed,last,forest,trace,fees,len,pay⟩ := ok.loop pre a
  rw [List.append_nil] at last trace
  obtain ⟨layout,size⟩ := ok.layout last
  have closed := layout.close
  have eq : (packed t b).reg (main (port 0)) = (packed t b).reg (main (slot (arg 9))) := by
    have z : t.reg (slot (arg 9)) = .nil := closed.empty
    simp [packed,main,closed.cursor,z]
  have run : refineCellRoutine.Runs (packed s a) (packed t b) (k+1) limit :=
    (whileNeq_finish loop eq).mono le_rfl (max_le le_rfl size)
  refine ⟨t,b,ys,es,_,ops,run,sweep_audit run,fixed,closed,forest,?_,fees,len,by omega⟩
  simpa [Refine.reserve,archiveReserve] using trace

end DCH.Unified.Merger.TwoPhaseEngine
