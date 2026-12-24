module

public import DCH.Merger.Machine.BridgeFiniteSupportGeometry

/-! Recover the two anchor shell pointers from the old event's endpoint
labels, read one neighbour on the fixed source, and serialize the four
new source pointers in the ticket layout used by FindBridge. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
open PointerMachine FingerTree.Code SourceSplice Capture RayScan CertificateDifference
open scoped Classical

def anchors (fromLeft : Bool) (slot : Reg) : Code := .seq (assign (.copy slot 36)) <|
  .seq (load 36 2 68) <| .seq (load 68 7 68) <| .seq (load 68 1 68) <|
  .seq (load 36 3 69) <| .seq (load 69 7 69) <| .seq (load 69 3 69) <| .seq (load 69 1 69) <|
  .seq (assign (.copy (if fromLeft then 69 else 68) 22)) <| .seq (assign (.copy (if fromLeft then 68 else 69) 70))
    (load 70 (link (!fromLeft)) 71)

theorem anchors_exec (g : Bool) (slot : Reg) (s : Mem) (e : EndpointIndex.Entry) (a b n : Cell)
    (cur : s.reg slot=.ptr e.event) (st : EndpointIndex.Stored s.heap e)
    (left_ : read s.heap e.incoming 1=some (.ptr a.addr))
    (right_ : read s.heap e.leftFirst 1=some (.ptr b.addr))
    (next_ : read s.heap (if g then b.addr else a.addr) (link (!g))=some (.ptr n.addr)) :
    ∃t,(anchors g slot).exec s=some t ∧ t.heap=s.heap ∧ t.reg 36=.ptr e.event ∧
      t.reg 22=.ptr (if g then a.addr else b.addr) ∧ t.reg 70=.ptr (if g then b.addr else a.addr) ∧ t.reg 71=.ptr n.addr ∧
      ∀k : Reg,k∉[22,36,68,69,70,71] → t.reg k=s.reg k := by
  let s0 := s.put 36 (.ptr e.event)
  let s1 := s0.put 68 (.ptr e.left)
  let s2 := s1.put 68 (.ptr e.leftFirst)
  let s3 := s2.put 68 (.ptr b.addr)
  let s4 := s3.put 69 (.ptr e.right)
  let s5 := s4.put 69 (.ptr e.rightFirst)
  let s6 := s5.put 69 (.ptr e.incoming)
  let s7 := s6.put 69 (.ptr a.addr)
  let s8 := s7.put 22 (.ptr (if g then a.addr else b.addr))
  let s9 := s8.put 70 (.ptr (if g then b.addr else a.addr))
  let t := s9.put 71 (.ptr n.addr)
  have r0 : (assign (.copy slot 36) : Code).exec s=some s0 := by simp [s0,assign,Script.exec,Atom.exec,Assignment.eval,cur]
  have r1 : (load 36 2 68).exec s0=some s1 := read_exec rfl st.ends.1
  have r2 : (load 68 7 68).exec s1=some s2 := read_exec rfl st.leftFirst
  have r3 : (load 68 1 68).exec s2=some s3 := read_exec rfl right_
  have r4 : (load 36 3 69).exec s3=some s4 := read_exec rfl st.ends.2
  have r5 : (load 69 7 69).exec s4=some s5 := read_exec rfl st.rightFirst
  have r6 : (load 69 3 69).exec s5=some s6 := read_exec rfl st.incoming
  have r7 : (load 69 1 69).exec s6=some s7 := read_exec rfl left_
  have r8 : (assign (.copy (if g then 69 else 68) 22) : Code).exec s7=some s8 := by cases g <;> rfl
  have r9 : (assign (.copy (if g then 68 else 69) 70) : Code).exec s8=some s9 := by cases g <;> rfl
  have r10 : (load 70 (link (!g)) 71).exec s9=some t := read_exec rfl next_
  refine ⟨t,by simp only [anchors,Script.exec,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,Option.bind_some],rfl,rfl,rfl,rfl,rfl,?_⟩
  intro k m
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at m
  simp [t,s9,s8,s7,s6,s5,s4,s3,s2,s1,s0,Store.put,m]

def lowReg (edited forward : Bool) : Reg :=
  if edited then (if forward then 22 else 23) else (if forward then 71 else 70)
def highReg (edited forward : Bool) : Reg :=
  if edited then (if forward then 23 else 22) else (if forward then 70 else 71)
def writeBack (d g : Bool) : Code := .seq (putField 36 2 (lowReg (!d) g)) <|
  .seq (putField 36 3 (highReg (!d) g)) <| .seq (putField 36 5 (lowReg d g)) (putField 36 6 (highReg d g))

def recorded (h : Storage) (p : Proposal) :=
  setField (setField (setField (setField h p.row 2 (.ptr p.a.addr)) p.row 3 (.ptr p.b.addr)) p.row 5 (.ptr p.c.addr)) p.row 6 (.ptr p.d.addr)

theorem write_exec (d g : Bool) (s : Mem) (p : Proposal) (cur : s.reg 36=.ptr p.row) (alive : p.row∈s.heap.keys)
    (a : s.reg (lowReg (!d) g)=.ptr p.a.addr) (b : s.reg (highReg (!d) g)=.ptr p.b.addr)
    (c : s.reg (lowReg d g)=.ptr p.c.addr) (k : s.reg (highReg d g)=.ptr p.d.addr) :
    (writeBack d g).exec s=some {s with heap:=recorded s.heap p} := by
  let aa : Mem := {s with heap:=setField s.heap p.row 2 (.ptr p.a.addr)}
  let bb : Mem := {aa with heap:=setField aa.heap p.row 3 (.ptr p.b.addr)}
  let cc : Mem := {bb with heap:=setField bb.heap p.row 5 (.ptr p.c.addr)}
  have aa_ : p.row∈aa.heap.keys := by simpa [aa,set_keys] using alive
  have bb_ : p.row∈bb.heap.keys := by simpa [bb,set_keys] using aa_
  have cc_ : p.row∈cc.heap.keys := by simpa [cc,set_keys] using bb_
  have w (m : Mem) (r : Reg) (v : Cell) (f : Fin 9) (ptr : m.reg 36=.ptr p.row) (live : p.row∈m.heap.keys) (val : m.reg r=.ptr v.addr) :
      (putField 36 f r).exec m=some {m with heap:=setField m.heap p.row f (.ptr v.addr)} := by
    simpa only [val] using (putField_exec (s:=m) (b:=36) (f:=f) (v:=r) ptr live)
  have wa := w s _ _ 2 cur alive a
  have wb := w aa _ _ 3 cur aa_ b
  have wc := w bb _ _ 5 cur bb_ c
  have wd := w cc _ _ 6 cur cc_ k
  exact (by simp only [writeBack,Script.exec,wa,wb,wc,wd,Option.bind_some,recorded,aa,bb,cc])

theorem recorded_keys (h : Storage) (p : Proposal) : (recorded h p).keys=h.keys := by simp [recorded,set_keys]

theorem recorded_read {h : Storage} {p : Proposal} (live : p.row∈h.keys) (j : ℕ) (f : Fin 9) :
    read (recorded h p) j f=
      if j=p.row ∧ f=6 then some (.ptr p.d.addr) else if j=p.row ∧ f=5 then some (.ptr p.c.addr) else
      if j=p.row ∧ f=3 then some (.ptr p.b.addr) else if j=p.row ∧ f=2 then some (.ptr p.a.addr) else read h j f := by
  unfold recorded
  repeat rw [set_read (by simpa only [set_keys] using live)]

theorem recorded_ticket {W J h} {q : FiniteQueue.Ticket} (col : Column h (q.id,q.x))
    (geo : q.proposal.edges.Meets q.x) (source : Sweep.SourcePair (W.xs false) (W.xs true) q.proposal)
    (private_ : ∀u d,W.room u d≠q.id) (cells : ∀i,HasPayload h (q.proposal.cells i)) :
    TicketAt W J q (recorded h q.proposal) := by
  obtain ⟨den,pos,num,scale⟩ := col
  have live : q.id∈h.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (fetch num).choose_spec.1)
  have read_ := recorded_read (p:=q.proposal) live
  have word (f : Fin 9) (n : f=0 ∨ f=1 ∨ f=7) (j : ℕ) : read (recorded h q.proposal) j f=read h j f := by
    rcases n with rfl|rfl|rfl <;> simp [read_]
  refine ⟨⟨by simp [read_],by simp [read_],by simp [read_],by simp [read_],?_⟩,
    ⟨den,pos,(word 0 (.inl rfl) _).trans num,(word 7 (.inr (.inr rfl)) _).trans scale⟩,
    geo,source,(recorded_keys h q.proposal).symm ▸ live,private_⟩
  intro i
  obtain ⟨edge,r,base,x,y⟩ := cells i
  have readX : read h (q.proposal.cells i).base 0=some (.scalar (q.proposal.cells i).point.1) := by simp [FingerTree.Code.read,base,x]
  have readY : read h (q.proposal.cells i).base 1=some (.scalar (q.proposal.cells i).point.2) := by simp [FingerTree.Code.read,base,y]
  obtain ⟨rec,addr,xx⟩ := fetch ((word 0 (.inl rfl) _).trans readX)
  exact ⟨(word 0 (.inl rfl) _).trans edge,rec,addr,xx,by simpa [FingerTree.Code.read,addr] using (word 1 (.inr (.inl rfl)) _).trans readY⟩

end DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
