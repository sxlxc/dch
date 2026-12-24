module

public import DCH.Merger.Machine.BridgeFiniteSupportCuts

/-! Rebuild one surviving incident equality ticket. All reads start from a
physical event row, its two public contacts, and the edited source guards.
Only the edited source can cost more than constant time. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
open PointerMachine FingerTree.Code SourceSplice Capture RayScan Overlay CertificateDifference
open scoped Classical

def rebuild (d g : Bool) (slot : Reg) : Routine R F :=
  .seq 5 ((anchors g slot).code 5) (.seq 5 (findEdited d g) ((writeBack d g).code 5))

def rebuildCost (d g : Bool) (slot : Reg) (n : ℕ) :=
  (anchors g slot).cost+1+(editedCost d g n+1+(writeBack d g).cost)

/-- The old directional cuts locate the facing shells. Their fixed source
is shared with the result, while the edited source is cut at the pivot. -/
structure Resident (xs : Bool→List Cell) (before_ : List Cell) (d g : Bool) (x : ℝ) (a b : Cell) where
  editedOther : Cell
  fixedOther : Cell
  editedCut : CrossingCut g before_ x (if g then a else b) editedOther
  fixedCut : CrossingCut (!g) (xs (!d)) x (if g then b else a) fixedOther

theorem survivor {J : Inputs} (ok : J.Legal) (gp : GeneralPosition J.points) (ex : exclusive J)
    (W : Context) (s : Mem) (d g : Bool) (slot : Reg) (e : EndpointIndex.Entry)
    (z : Tagged) (seen : z∈J.eventSet) (finite : z.tag=.finite)
    (old pre packet post : List Cell) (pivot a b : Cell) (arc : Resident W.xs old d g z.point.1 a b)
    (oldCut : oriented g old=pre++pivot::post) (newCut : oriented g (W.xs d)=pre++packet++post)
    (sortOld : (oriented g old).Pairwise fun u v => axis g u.point<axis g v.point)
    (distinct : (if g then a.addr else b.addr)=pivot.addr → (if g then a else b)=pivot)
    (points : ∀i,(W.xs i).map Cell.point=UpperChain (J.side i).toFinset)
    (sources : ∀i,Thread s.heap (W.roots i) (W.xs i)) (header_ : s.reg (header d)=.ptr (W.roots d))
    (index : EndpointIndex.Stored s.heap e) (port : s.reg slot=.ptr e.event)
    (first : read s.heap e.incoming 1=some (.ptr a.addr)) (last : read s.heap e.leftFirst 1=some (.ptr b.addr))
    (removed : s.reg 6=.ptr pivot.addr) (guard_ : s.reg (predReg g)=word pre.getLast?)
    (col : Column s.heap (e.event,z.point.1)) (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (private_ : ∀u f,W.room u f≠e.event) :
    ∃(t : Mem) (q : FiniteQueue.Ticket),(rebuild d g slot).Runs s t (rebuildCost d g slot packet.length) s.size ∧
      q.id=e.event ∧ q.tagged=z ∧ TicketAt W J q t.heap ∧ t.heap=recorded s.heap q.proposal ∧
      ∀k : Reg,k∉[22,23,30,31,32,36,37,68,69,70,71] → t.reg k=s.reg k := by
  obtain ⟨q,id,tg,x,meet,source⟩ := target ok gp ex W.xs points seen finite e.event
  have fixed := target_cuts source meet (!d) (!g)
  have editedTarget := target_cuts source meet d g
  have fixEq := (x ▸ fixed).unique arc.fixedCut (oriented_sort (points (!d)) (!g))
  obtain ⟨oa,ob,oldArc⟩ := arc.editedCut.cut
  obtain ⟨na,nb,newArc⟩ := editedTarget.cut
  have fixedLink := arc.fixedCut.linked (sources (!d))
  have link_ : read s.heap (if g then b.addr else a.addr) (link (!g))=some (.ptr arc.fixedOther.addr) := by
    cases g <;> exact fixedLink
  obtain ⟨u,start_,heap,row,cur,anchor,next_,keep⟩ := anchors_exec g slot s e a b arc.fixedOther port index first last link_
  have keepG (k : Reg) (m : k∉[22,36,68,69,70,71]) := keep k m
  let data : Row := (e.event,z.point.1)
  have anchorPtr : u.reg 22=.ptr (if g then a else b).addr := by cases g <;> exact cur
  have sep : (if g then a else b).addr=pivot.addr → (if g then a else b)=pivot := by cases g <;> exact distinct
  obtain ⟨v,walk,out,lo_,hi_,frame_⟩ := edited d g u (W.roots d) (W.xs d) pre packet post pivot (if g then a else b)
    arc.editedOther (near q.proposal d g) (far q.proposal d g) oa ob na nb data newCut (oldCut.symm.trans oldArc)
    (newCut.symm.trans newArc) (oldCut ▸ sortOld) (oriented_sort (points d) g)
    ⟨arc.editedCut.lower,arc.editedCut.upper⟩ ⟨by simpa only [data,←x] using editedTarget.lower,by simpa only [data,←x] using editedTarget.upper⟩ sep
    (heap ▸ sources d) anchorPtr ((keep _ (by cases d <;> decide)).trans header_)
    ((keep 6 (by decide)).trans removed) ((keep _ (by cases g <;> decide)).trans guard_)
    (heap ▸ col) row ((keep 5 (by decide)).trans nul) ((keep 19 (by decide)).trans zero)
  have finalHeap := out.trans heap
  have id_ : v.reg 36=.ptr q.proposal.row := (frame_ 36 (by decide)).trans (row.trans (congrArg Word.ptr id.symm))
  have col_ : Column v.heap (q.id,q.x) := by rw [finalHeap,id,x];exact col
  have live : q.proposal.row∈v.heap.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (fetch col_.choose_spec.2.1).choose_spec.1)
  have left_ : v.reg 70=.ptr (near q.proposal (!d) (!g)).addr := by
    rw [frame_ 70 (by decide),fixEq.1];cases g <;> exact anchor
  have right_ : v.reg 71=.ptr (far q.proposal (!d) (!g)).addr := (frame_ 71 (by decide)).trans (fixEq.2 ▸ next_)
  have writes := write_exec d g v q.proposal id_ live (by cases d <;> cases g <;> first | exact lo_ | exact hi_ | exact left_ | exact right_)
    (by cases d <;> cases g <;> first | exact lo_ | exact hi_ | exact left_ | exact right_)
    (by cases d <;> cases g <;> first | exact lo_ | exact hi_ | exact left_ | exact right_)
    (by cases d <;> cases g <;> first | exact lo_ | exact hi_ | exact left_ | exact right_)
  have exec_ := Routine.seq_runs 5 (Script.sound _ 5 start_).1 (Routine.seq_runs 5 walk (Script.sound _ 5 writes).1)
  have stored_ := recorded_ticket (W:=W) (J:=J) col_ meet source (id ▸ private_) (fun i => by
    rw [finalHeap]
    fin_cases i <;> first
    | exact Chain.hasPayload (sources false).cells source.left.members.1
    | exact Chain.hasPayload (sources false).cells source.left.members.2
    | exact Chain.hasPayload (sources true).cells source.right.members.1
    | exact Chain.hasPayload (sources true).cells source.right.members.2)
  refine ⟨_,q,exec_.mono le_rfl (by simp [Store.size,finalHeap,heap]),id,tg,stored_,congrArg (fun h => recorded h q.proposal) finalHeap,?_⟩
  intro k safe
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
  exact (frame_ k (by simp [safe])).trans (keep k (by simp [safe]))

end DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
