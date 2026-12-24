module

public import DCH.Merger.Machine.BridgeCrossingDispatch

/-! Starting at a source cursor, locate the consecutive edge whose
open horizontal span contains a vertical endpoint ray. The scan stops
at the first edge passing the ray, including an unsuccessful boundary
test, and leaves both supporting shell pointers in registers. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay Set
open scoped Classical

def bracket (x : ℝ) : List Cell→Option (Cell×Cell)
  | a::b::bs => if x<b.point.1 then (if a.point.1<x then some (a,b) else none) else bracket x (b::bs)
  | _ => none

def visits (x : ℝ) : List Cell→ℕ
  | [] => 0
  | [_] => 1
  | _::b::bs => if x<b.point.1 then 1 else 1+visits x (b::bs)

theorem visits_le (x : ℝ) (xs : List Cell) : visits x xs≤xs.length := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | _::b::bs =>
    have smaller := visits_le x (b::bs)
    rw [visits]
    split <;> simp only [List.length_cons] at * <;> omega
termination_by xs.length

def stop (found : Bool) : Code := .seq (if found then assign (.copy 22 18) else assign (.clear 18)) (set 37 0)

def step : Code := .seq (load 22 1 23) <| .branch (.equal 23 5) (stop false) <|
  .seq (getX 23 31) <| .branch (.less 30 31)
    (.seq (getX 22 31) (.branch (.less 31 30) (stop true) (stop false)))
    (assign (.copy 23 22))

def loop : Routine R F := .repeatWhile (.less 19 37) 5 (step.code 5)
def cost (x : ℝ) (xs : List Cell) := (step.cost+2)*visits x xs+1
def safe (k : Reg) := k∉[18,22,23,31,37]

def Ports (s : Mem) (o : Option (Cell×Cell)) : Prop :=
  s.reg 18=word (o.map Prod.fst) ∧ ∀ a b,o=some (a,b) → s.reg 22=.ptr a.addr ∧ s.reg 23=.ptr b.addr

private theorem halt (s : Mem) (found : Bool) :
    (stop found).exec s=some ((s.put 18 (if found then s.reg 22 else .nil)).put 37 (.scalar 0)) := by cases found <;> rfl

private theorem zero_done {s : Mem} (z : s.reg 19=.scalar 0) (off : s.reg 37=.scalar 0) : loop.Runs s s 1 s.size := by
  have test : (Comparison.less 19 37).target s=some false := by simp [Comparison.target,z,off]
  exact Routine.while_done (body:=step.code 5) (reg:=5) test

theorem loop_run (x : ℝ) (a : Cell) (as : List Cell) (s : Mem) (source : Chain s.heap 1 (a::as))
    (cur : s.reg 22=.ptr a.addr) (column : s.reg 30=.scalar x)
    (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (on_ : s.reg 37=.scalar 1) :
    ∃ t,loop.Runs s t (cost x (a::as)) s.size ∧ t.heap=s.heap ∧ Ports t (bracket x (a::as)) ∧
      ∀ k,safe k → t.reg k=s.reg k := by
  induction as generalizing a s with
  | nil =>
    let u := s.put 23 .nil
    let t := (u.put 18 .nil).put 37 (.scalar 0)
    have ⟨row,lk,_,nxt,_⟩ := source
    have link : read s.heap a.addr 1=some .nil := by simp [FingerTree.Code.read,lk,nxt,head]
    have rd : (load 22 1 23).exec s=some u := read_exec cur link
    have go : (Comparison.less 19 37).target s=some true := by norm_num [Comparison.target,zero,on_]
    have act : step.exec s=some t := by simp [step,Script.exec,rd,Comparison.target,u,Store.put,nul,halt,t]
    have run := Routine.while_step go (Script.sound _ 5 act).1 (zero_done (s:=t) zero rfl)
    refine ⟨t,run.mono (by simp [cost,visits]) (by simp [t,u,Store.size,Store.put]),rfl,⟨rfl,by simp [bracket]⟩,?_⟩
    intro k h;simp only [safe,List.mem_cons,not_or] at h;simp [t,u,Store.put,h]
  | cons b bs ih =>
    let u := s.put 23 (.ptr b.addr)
    let v := (u.put 31 (.ptr b.base)).put 31 (.scalar b.point.1)
    have ⟨row,lk,_,nxt,_⟩ := source
    have link : read s.heap a.addr 1=some (.ptr b.addr) := by simp [FingerTree.Code.read,lk,nxt,head]
    have rd : (load 22 1 23).exec s=some u := read_exec cur link
    have loadB : (getX 23 31).exec u=some v := getX_exec (Chain.hasPayload source (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
    have go : (Comparison.less 19 37).target s=some true := by norm_num [Comparison.target,zero,on_]
    have next_ : (Comparison.equal 23 5).target u=some false := by simp [Comparison.target,u,Store.put,nul]
    have cmp : (Comparison.less 30 31).target v=some (decide (x<b.point.1)) := by simp [Comparison.target,v,u,Store.put,column]
    by_cases hit : x<b.point.1
    · let w := (v.put 31 (.ptr a.base)).put 31 (.scalar a.point.1)
      have loadA : (getX 22 31).exec v=some w := getX_exec (Chain.hasPayload source List.mem_cons_self) cur
      let take := decide (a.point.1<x)
      let t := (w.put 18 (if take then .ptr a.addr else .nil)).put 37 (.scalar 0)
      have lo : (Comparison.less 31 30).target w=some take := by simp [Comparison.target,w,v,u,Store.put,column,take]
      have act : step.exec s=some t := by
        simp only [step,Script.exec,rd,Option.bind_some,next_,Bool.false_eq_true,ite_false,loadB,cmp,decide_eq_true hit,ite_true,loadA,lo]
        by_cases earlier : a.point.1<x <;> simp [earlier,w,v,u,t,take,Store.put,cur,halt]
      have run := Routine.while_step go (Script.sound _ 5 act).1 (zero_done (s:=t) zero rfl)
      refine ⟨t,run.mono (by simp [cost,visits,hit]) (by simp [t,w,v,u,Store.size,Store.put]),rfl,?_,?_⟩
      · by_cases earlier : a.point.1<x
        · simp [Ports,bracket,hit,earlier,word,t,take,w,v,u,Store.put,cur]
        · simp [Ports,bracket,hit,earlier,word,t,take,Store.put]
      · intro k h;simp only [safe,List.mem_cons,not_or] at h;simp [t,w,v,u,Store.put,h]
    · let w := v.put 22 (.ptr b.addr)
      have act : step.exec s=some w := by
        simp only [step,Script.exec,rd,Option.bind_some,next_,Bool.false_eq_true,ite_false,loadB,cmp,decide_eq_false hit]
        rfl
      obtain ⟨t,tail,heap,result,regs⟩ := ih b w source.tail rfl column nul zero on_
      have run := Routine.while_step go (Script.sound _ 5 act).1 tail
      refine ⟨t,run.mono (by simp [cost,visits,hit,Nat.mul_add];omega) (by simp [w,v,u,Store.size,Store.put]),
        heap,by simpa only [bracket,hit,ite_false] using result,?_⟩
      intro k h
      rw [regs k h];simp only [safe,List.mem_cons,not_or] at h;simp [w,v,u,Store.put,h]

end DCH.Merger.Physical.BridgeCode.RayScan
