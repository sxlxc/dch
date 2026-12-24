module

public import DCH.Merger.Machine.BridgeFiniteIndexImage

/-! Recover a source edge of a surviving finite crossing from one facing
shell. The search follows successors or predecessors and compares the stored
positive-denominator column without division. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
open PointerMachine FingerTree.Code SourceSplice RayScan CertificateDifference
open scoped Classical

def link (forward : Bool) : Fin 9 := if forward then 1 else 8
def before (forward : Bool) (x : ℝ) (c : Cell) := if forward then c.point.1<x else x<c.point.1

def step (forward : Bool) : Code := .seq (load 22 (link forward) 23) <|
  .seq (getX 23 31) <| .seq (assign (.arithmetic .mul 31 32 31)) <|
    .branch (if forward then .less 31 30 else .less 30 31) (assign (.copy 23 22)) (set 37 0)

def loop (forward : Bool) : Routine R F := .repeatWhile (.less 19 37) 5 ((step forward).code 5)
def search (forward : Bool) : Routine R F := .seq 5
  ((.seq (load 36 0 30) <| .seq (load 36 7 32) (set 37 1) : Code).code 5) (loop forward)

def work (forward : Bool) (advances : ℕ) := ((step forward).cost+2)*(advances+1)+1

private theorem step_run (forward : Bool) (s : Mem) (a b : Cell) (x scale : ℝ)
    (ptr : s.reg 22=.ptr a.addr) (next_ : read s.heap a.addr (link forward)=some (.ptr b.addr))
    (payload : HasPayload s.heap b) (pos : 0<scale) (num : s.reg 30=.scalar (x*scale))
    (den : s.reg 32=.scalar scale) :
    ∃t,(step forward).exec s=some t ∧ t.heap=s.heap ∧ t.reg 23=.ptr b.addr ∧
      t.reg 22=(if before forward x b then .ptr b.addr else .ptr a.addr) ∧
      t.reg 37=(if before forward x b then s.reg 37 else .scalar 0) ∧
      ∀k : Reg,k∉[22,23,31,37] → t.reg k=s.reg k := by
  let u := s.put 23 (.ptr b.addr)
  let v := (u.put 31 (.ptr b.base)).put 31 (.scalar b.point.1)
  let w := v.put 31 (.scalar (b.point.1*scale))
  have rd : (load 22 (link forward) 23).exec s=some u := read_exec ptr next_
  have rdX : (getX 23 31).exec u=some v := getX_exec payload rfl
  have mul : (assign (.arithmetic .mul 31 32 31) : Code).exec v=some w := by
    simp [assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,v,w,u,Store.put,den]
  have test : (if forward then Comparison.less (31:Reg) 30 else .less 30 31).target w=some (decide (before forward x b)) := by
    cases forward <;> simp [Comparison.target,before,w,v,u,Store.put,num,pos]
  by_cases go : before forward x b
  · refine ⟨w.put 22 (.ptr b.addr),?_,rfl,rfl,by simp [go,Store.put],by simp [go,w,v,u,Store.put],?_⟩
    · simp only [step,Script.exec,rd,Option.bind_some,rdX,mul,test,decide_eq_true go,ite_true]
      rfl
    · intro k safe
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
      simp [w,v,u,Store.put,safe]
  · refine ⟨w.put 37 (.scalar 0),?_,rfl,rfl,by simp [go,w,v,u,Store.put,ptr],by simp [go,Store.put],?_⟩
    · simp only [step,Script.exec,rd,Option.bind_some,rdX,mul,test,decide_eq_false go,Bool.false_eq_true,ite_false]
      rfl
    · intro k safe
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
      simp [w,v,u,Store.put,safe]

theorem loop_run (forward : Bool) (s : Mem) (pre : List Cell) (a b : Cell) (x scale : ℝ)
    (links : Links s.heap (link forward) ((pre++[a]).map Cell.addr) (.ptr b.addr))
    (ptr : s.reg 22=nextAt ((pre++[a]).map Cell.addr) .nil)
    (payload : ∀c∈pre++[a,b],HasPayload s.heap c)
    (early : ∀c∈pre++[a],before forward x c) (stop : ¬before forward x b)
    (pos : 0<scale) (num : s.reg 30=.scalar (x*scale)) (den : s.reg 32=.scalar scale)
    (zero : s.reg 19=.scalar 0) (active : s.reg 37=.scalar 1) :
    ∃t,(loop forward).Runs s t (work forward pre.length) s.size ∧ t.heap=s.heap ∧
      t.reg 22=.ptr a.addr ∧ t.reg 23=.ptr b.addr ∧
      ∀k : Reg,k∉[22,23,31,37] → t.reg k=s.reg k := by
  have test : (Comparison.less 19 37).target s=some true := by norm_num [Comparison.target,zero,active]
  induction pre generalizing s with
  | nil =>
    obtain ⟨t,act,heap,next_,curr,bit,regs⟩ := step_run forward s a b x scale ptr links.1 (payload b (by simp)) pos num den
    have done_ : (Comparison.less 19 37).target t=some false := by simp [Comparison.target,regs 19 (by decide),zero,bit,stop]
    have go := Routine.while_step test (Script.sound _ 5 act).1 (Routine.while_done (body:=(step forward).code 5) (reg:=5) done_)
    exact ⟨t,go.mono (by simp [work]) (by simp [Store.size,heap]),heap,by simpa [stop] using curr,next_,regs⟩
  | cons c cs ih =>
    let next := (cs++[a]).head (by simp)
    have mark : nextAt ((cs++[a]).map Cell.addr) (.ptr b.addr)=.ptr next.addr := by cases cs <;> rfl
    have head_ : next∈cs++[a] := List.head_mem _
    have live : next∈c::cs++[a,b] := by
      apply List.mem_cons_of_mem
      simpa [List.append_assoc] using List.mem_append_left [b] head_
    obtain ⟨w,act,heap,_,curr,bit,regs⟩ := step_run forward s c next x scale ptr (links.1.trans (congrArg some mark)) (payload next live) pos num den
    have inside := early next (List.mem_cons_of_mem _ head_)
    have beg : w.reg 22=nextAt ((cs++[a]).map Cell.addr) .nil := by rw [curr,ite_eq_left inside];cases cs <;> rfl
    have on_ : w.reg 37=.scalar 1 := by rw [bit,ite_eq_left inside,active]
    obtain ⟨t,tail,hw,low,hi,keep⟩ := ih w (heap ▸ links.2) beg (fun z m => heap ▸ payload z (.tail _ m))
      (fun z m => early z (.tail _ m)) ((regs 30 (by decide)).trans num) ((regs 32 (by decide)).trans den)
      ((regs 19 (by decide)).trans zero) on_ (by norm_num [Comparison.target,regs 19 (by decide),zero,on_])
    have go := Routine.while_step test (Script.sound _ 5 act).1 tail
    exact ⟨t,go.mono (by simp [work,Nat.mul_add];omega) (by simp [Store.size,heap]),hw.trans heap,low,hi,fun k m => (keep k m).trans (regs k m)⟩

theorem run (forward : Bool) (s : Mem) (pre : List Cell) (a b : Cell) (q : Row)
    (links : Links s.heap (link forward) ((pre++[a]).map Cell.addr) (.ptr b.addr))
    (ptr : s.reg 22=nextAt ((pre++[a]).map Cell.addr) .nil)
    (payload : ∀c∈pre++[a,b],HasPayload s.heap c)
    (early : ∀c∈pre++[a],before forward q.2 c) (stop : ¬before forward q.2 b)
    (col : Column s.heap q) (event : s.reg 36=.ptr q.1) (zero : s.reg 19=.scalar 0) :
    ∃t,(search forward).Runs s t (((.seq (load 36 0 30) <| .seq (load 36 7 32) (set 37 1) : Code).cost+1)+work forward pre.length) s.size ∧ t.heap=s.heap ∧
      t.reg 22=.ptr a.addr ∧ t.reg 23=.ptr b.addr ∧
      ∀k : Reg,k∉[22,23,30,31,32,37] → t.reg k=s.reg k := by
  obtain ⟨scale,pos,num,den⟩ := col
  let u := s.put 30 (.scalar (q.2*scale))
  let v := u.put 32 (.scalar scale)
  let w := v.put 37 (.scalar 1)
  have rd : (load 36 0 30).exec s=some u := read_exec event num
  have rd' : (load 36 7 32).exec u=some v := read_exec (s:=u) event den
  have init : (.seq (load 36 0 30) <| .seq (load 36 7 32) (set 37 1) : Code).exec s=some w := by
    simp [Script.exec,rd,rd',set,assign,Atom.exec,Assignment.eval,w]
  obtain ⟨t,run,heap,lo,hi,regs⟩ := loop_run forward w pre a b q.2 scale links ptr payload early stop pos rfl rfl zero rfl
  refine ⟨t,(Routine.seq_runs 5 (Script.sound _ 5 init).1 run).mono le_rfl
    (by simp [w,v,u,Store.size,Store.put]),heap,lo,hi,?_⟩
  intro k safe
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
  rw [regs k (by simp [safe])]
  simp [w,v,u,Store.put,safe]

end DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
