module

public import DCH.Merger.Machine.BridgeFiniteStoredResident

/-! Adapt the local crossing search to the real Remove/Replace register
ports. The tagged row itself supplies the pivot's public locator. The
source neighbours are read from the still-live removed shell. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
open PointerMachine FingerTree.Code SourceSplice Capture RayScan Overlay CertificateDifference
open scoped Classical

def guardField (g : Bool) : Fin 9 := if g then 8 else 1
def endpointField (g : Bool) : Fin 9 := if g then 2 else 3

def prime (d g : Bool) (slot : Reg) : Code := .seq (load slot (endpointField g) 72) <|
  .seq (assign (.copy 6 73)) <| .seq (assign (.copy (predReg g) 74)) <|
  .seq (load 72 (SharedHandle.side d) 6) (load 6 (guardField g) (predReg g))

def restore (g : Bool) : Code := .seq (assign (.copy 73 6)) (assign (.copy 74 (predReg g)))

def prepareOne (d g : Bool) (slot : Reg) : Routine R F := .seq 5 ((prime d g slot).code 5) <|
  .seq 5 (rebuild d g slot) ((restore g).code 5)

def oneCost (d g : Bool) (slot : Reg) (n : ℕ) :=
  (prime d g slot).cost+1+(rebuildCost d g slot n+1+(restore g).cost)

private theorem prime_exec (d g : Bool) (slot : Reg) (s : Mem) (e : EndpointIndex.Entry) (pivot : Cell)
    (idx : EndpointIndex.Stored s.heap e) (port : s.reg slot=.ptr e.event)
    (shell : read s.heap (if g then e.left else e.right) (SharedHandle.side d)=some (.ptr pivot.addr))
    (guard_ : Word) (guardRead : read s.heap pivot.addr (guardField g)=some guard_) :
    ∃t,(prime d g slot).exec s=some t ∧ t.heap=s.heap ∧ t.reg 6=.ptr pivot.addr ∧ t.reg (predReg g)=guard_ ∧
      t.reg 73=s.reg 6 ∧ t.reg 74=s.reg (predReg g) ∧ ∀k : Reg,k∉[72,73,74,6,predReg g] → t.reg k=s.reg k := by
  let a := s.put 72 (.ptr (if g then e.left else e.right))
  let b := a.put 73 (s.reg 6)
  let c := b.put 74 (s.reg (predReg g))
  let u := c.put 6 (.ptr pivot.addr)
  let t := u.put (predReg g) guard_
  have ep : read s.heap e.event (endpointField g)=some (.ptr (if g then e.left else e.right)) := by cases g;exact idx.ends.2;exact idx.ends.1
  have r0 : (load slot (endpointField g) 72 : Code).exec s=some a := read_exec port ep
  have r1 : (assign (.copy 6 73) : Code).exec a=some b := rfl
  have r2 : (assign (.copy (predReg g) 74) : Code).exec b=some c := by cases g <;> rfl
  have r3 : (load 72 (SharedHandle.side d) 6 : Code).exec c=some u := read_exec rfl shell
  have r4 : (load 6 (guardField g) (predReg g) : Code).exec u=some t := read_exec rfl guardRead
  refine ⟨t,by simp only [prime,Script.exec,r0,r1,r2,r3,r4,Option.bind_some],rfl,by cases g <;> rfl,by simp [t,Store.put],by cases g <;> rfl,by cases g <;> rfl,?_⟩
  intro k m
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at m
  simp [t,u,c,b,a,Store.put,m]

structure Packet (W : Context) (I : Inputs) (d g : Bool) (z : Tagged) (addr : Tagged→ℕ) (n : ℕ) where
  before : List Cell
  pre : List Cell
  middle : List Cell
  post : List Cell
  pivot : Cell
  first : Cell
  last : Cell
  arc : Resident W.xs before d g z.point.1 first last
  oldCut : oriented g before=pre++pivot::post
  newCut : oriented g (W.xs d)=pre++middle++post
  width : middle.length≤n
  ordered : (oriented g before).Pairwise fun u v => axis g u.point<axis g v.point
  unique : (if g then first.addr else last.addr)=pivot.addr → (if g then first else last)=pivot

def eventEntry (W : Context) (I : Inputs) (addr : Tagged→ℕ) (z : Tagged) :=
  EndpointIndex.entry W.loc W.room (addr z) (RequestQueue.partner I z)

structure Packet.At {W I d g z addr n} (P : Packet W I d g z addr n) (s : Mem) : Prop where
  idx : EndpointIndex.Stored s.heap (eventEntry W I addr z)
  first : read s.heap (eventEntry W I addr z).incoming 1=some (.ptr P.first.addr)
  last : read s.heap (eventEntry W I addr z).leftFirst 1=some (.ptr P.last.addr)
  pivot : read s.heap (if g then (eventEntry W I addr z).left else (eventEntry W I addr z).right) (SharedHandle.side d)=some (.ptr P.pivot.addr)
  guard_ : read s.heap P.pivot.addr (guardField g)=some (word P.pre.getLast?)
  column : Column s.heap (addr z,z.point.1)
  private_ : ∀u f,W.room u f≠addr z

theorem one {W I J d g z addr n} (P : Packet W I d g z addr n) (slot : Reg) (s : Mem) (kSlot : slot=66 ∨ slot=67)
    (ok : J.Legal) (gp : GeneralPosition J.points) (ex : exclusive J) (seen : z∈J.eventSet) (finite : z.tag=.finite)
    (at_ : P.At s) (port : s.reg slot=.ptr (addr z))
    (points : ∀i,(W.xs i).map Cell.point=UpperChain (J.side i).toFinset) (sources : ∀i,Thread s.heap (W.roots i) (W.xs i))
    (header_ : s.reg (header d)=.ptr (W.roots d)) (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃(t : Mem) (q : FiniteQueue.Ticket),(prepareOne d g slot).Runs s t (oneCost d g slot n) s.size ∧
      q.id=addr z ∧ q.tagged=z ∧ TicketAt W J q t.heap ∧ t.heap=recorded s.heap q.proposal ∧
      ∀k : Reg,k∉[22,23,30,31,32,36,37,68,69,70,71,72,73,74] → t.reg k=s.reg k := by
  let e := eventEntry W I addr z
  obtain ⟨u,launch,heap,removed,guard_,saved,bank,regs⟩ := prime_exec d g slot s e P.pivot at_.idx port at_.pivot _ at_.guard_
  have slot_ : u.reg slot=.ptr e.event := (regs slot (by rcases kSlot with rfl|rfl <;> cases g <;> decide)).trans port
  obtain ⟨v,q,body,id,tg,valid,after_,keep⟩ := survivor ok gp ex W u d g slot e z seen finite P.before P.pre P.middle P.post
    P.pivot P.first P.last P.arc P.oldCut P.newCut P.ordered P.unique points (heap ▸ sources)
    ((regs _ (by cases d <;> cases g <;> decide)).trans header_) (heap ▸ at_.idx) slot_ (heap ▸ at_.first) (heap ▸ at_.last)
    removed guard_ (heap ▸ at_.column) ((regs 5 (by cases g <;> decide)).trans nul)
    ((regs 19 (by cases g <;> decide)).trans zero) at_.private_
  let w := v.put 6 (s.reg 6)
  let t := w.put (predReg g) (s.reg (predReg g))
  have back : (assign (.copy 73 6) : Code).exec v=some w := by
    simp [assign,Script.exec,Atom.exec,Assignment.eval,w,(keep 73 (by decide)).trans saved]
  have back' : (assign (.copy 74 (predReg g)) : Code).exec w=some t := by
    simp [assign,Script.exec,Atom.exec,Assignment.eval,t,w,Store.put,(keep 74 (by decide)).trans bank]
  have finish : (restore g).exec v=some t := by simp only [restore,Script.exec,back,back',Option.bind_some]
  have full := Routine.seq_runs 5 (Script.sound _ 5 launch).1 (Routine.seq_runs 5 body (Script.sound _ 5 finish).1)
  have limited := Nat.mul_le_mul_left ((step g).cost+2) (Nat.add_le_add_right P.width 1)
  refine ⟨t,q,full.mono (by unfold oneCost rebuildCost editedCost work at *;omega) (by simp [Store.size,after_,recorded_keys,heap]),id,tg,valid,after_.trans (congrArg (fun h => recorded h q.proposal) heap),?_⟩
  intro k safe
  by_cases reserved : k=predReg g
  · subst k;simp [t,Store.put]
  by_cases old : k=6
  · subst k;simp [t,w,Store.put,reserved]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
  have same := (keep k (by simp [safe])).trans (regs k (by simp [safe,old,reserved]))
  simpa [t,w,Store.put,reserved,old] using same

end DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
