module

public import DCH.Merger.Machine.BridgeRayCredit

/-! Reposition a persistent endpoint finger in either source-thread
direction. The native loop returns the exact new cursor and successor,
and takes one iteration for each crossed input plus its final test. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay
open scoped Classical

def oriented (left : Bool) (xs : List Cell) := if left then xs else xs.reverse
def field (left : Bool) : Fin 9 := if left then 1 else 8

theorem frontier_suffix (d : Bool) (x : ℝ) (xs : List Cell) : (frontier d x xs)<:+xs := by
  match xs with
  | [] | [_] => exact ⟨[],rfl⟩
  | a::b::bs =>
    rw [frontier];split
    · exact ⟨[],rfl⟩
    · exact (frontier_suffix d x (b::bs)).trans ⟨[a],rfl⟩
termination_by xs.length

theorem frontier_advance {d : Bool} {x y : ℝ} (xy : x≤y) (xs : List Cell) :
    frontier d y (frontier d x xs)=frontier d y xs := by
  match xs with
  | [] | [_] => rfl
  | a::b::bs =>
    by_cases next : x<axis d b.point
    · rw [show frontier d x (a::b::bs)=a::b::bs by simp [frontier,next]]
    · have past := (le_of_not_gt next).trans xy
      simpa only [frontier,next,ite_false,not_lt.mpr past] using frontier_advance xy (b::bs)
termination_by xs.length

def nextTest (left : Bool) : Comparison R := if left then .less 30 31 else .less 31 30
def fingerStep (left : Bool) : Code := .seq (load 22 (field left) 23) <| .branch (.equal 23 5) (set 37 0) <|
  .seq (getX 23 31) (.branch (nextTest left) (set 37 0) (assign (.copy 23 22)))
def fingerLoop (left : Bool) : Routine R F := .repeatWhile (.less 19 37) 5 ((fingerStep left).code 5)
def unit (left : Bool) := (fingerStep left).cost+2
def finger (left : Bool) : Routine R F := .branch (.equal 22 5) ((assign (.clear 23) : Code).code 5)
  (.seq 5 (start.code 5) (fingerLoop left))

def positioned (s : Mem) (xs : List Cell) := s.reg 22=word xs.head? ∧ s.reg 23=word xs.tail.head?
def fingerSafe (k : Reg) := k∉[22,23,30,31,37]

private theorem done_ (s : Mem) (left : Bool) (z : s.reg 19=.scalar 0) (flag : s.reg 37=.scalar 0) :
    (fingerLoop left).Runs s s 1 s.size := Routine.while_done (by simp [Comparison.target,z,flag])

theorem finger_loop (left : Bool) (tip : Point) (a : Cell) (as : List Cell) (s : Mem)
    (ls : Links s.heap (field left) ((a::as).map Cell.addr) .nil) (data : ∀ c∈a::as,HasPayload s.heap c)
    (cur : s.reg 22=.ptr a.addr) (x : s.reg 30=.scalar tip.1) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (on_ : s.reg 37=.scalar 1) :
    let key := axis left tip
    ∃ t,(fingerLoop left).Runs s t (unit left*((crossed left key (a::as)).length+1)+1) s.size ∧ t.heap=s.heap ∧
      positioned t (frontier left key (a::as)) ∧ ∀ k,fingerSafe k → t.reg k=s.reg k := by
  induction as generalizing a s with
  | nil =>
    let u := s.put 23 .nil
    let t := u.put 37 (.scalar 0)
    have rd : (load 22 (field left) 23 : Code).exec s=some u := read_exec cur ls.1
    have act : (fingerStep left).exec s=some t := by simp [fingerStep,Script.exec,rd,Comparison.target,u,t,Store.put,nil_,set,assign,Atom.exec,Assignment.eval]
    have go : (Comparison.less 19 37).target s=some true := by norm_num [Comparison.target,zero,on_]
    have run := Routine.while_step go (Script.sound _ 5 act).1 (done_ t left zero rfl)
    exact ⟨t,run.mono (by simp [unit,crossed]) (by simp [u,t,Store.put,Store.size]),rfl,⟨cur,rfl⟩,
      fun k h => by simp only [fingerSafe,List.mem_cons,not_or] at h;simp [t,u,Store.put,h]⟩
  | cons b bs ih =>
    let u := s.put 23 (.ptr b.addr)
    let v := (u.put 31 (.ptr b.base)).put 31 (.scalar b.point.1)
    have rd : (load 22 (field left) 23 : Code).exec s=some u := read_exec cur ls.1
    have loadB : (getX 23 31).exec u=some v := getX_exec (data _ (.tail _ List.mem_cons_self)) rfl
    have go : (Comparison.less 19 37).target s=some true := by norm_num [Comparison.target,zero,on_]
    have present : (Comparison.equal 23 5).target u=some false := by simp [Comparison.target,u,Store.put,nil_]
    have cmp : (nextTest left).target v=some (decide (axis left tip<axis left b.point)) := by
      cases left <;> simp [nextTest,axis,Comparison.target,v,u,Store.put,x]
    by_cases stop : axis left tip<axis left b.point
    · let t := v.put 37 (.scalar 0)
      have act : (fingerStep left).exec s=some t := by
        simp only [fingerStep,Script.exec,rd,Option.bind_some,present,Bool.false_eq_true,ite_false,loadB,cmp,decide_eq_true stop,ite_true];rfl
      have run := Routine.while_step go (Script.sound _ 5 act).1 (done_ t left zero rfl)
      refine ⟨t,run.mono (by simp [unit,crossed,stop]) (by simp [t,v,u,Store.size,Store.put]),rfl,?_,?_⟩
      · simp [positioned,frontier,stop,t,v,u,Store.put,word,cur]
      · intro k h;simp only [fingerSafe,List.mem_cons,not_or] at h;simp [t,v,u,Store.put,h]
    · let w := v.put 22 (.ptr b.addr)
      have act : (fingerStep left).exec s=some w := by
        simp only [fingerStep,Script.exec,rd,Option.bind_some,present,Bool.false_eq_true,ite_false,loadB,cmp,decide_eq_false stop];rfl
      obtain ⟨t,tail,heap,ports,regs⟩ := ih b w ls.2 (fun c m => data c (.tail _ m)) rfl x nil_ zero on_
      have run := Routine.while_step go (Script.sound _ 5 act).1 tail
      refine ⟨t,run.mono (by simp [crossed,stop,unit,Nat.mul_add];omega) (by simp [w,v,u,Store.size,Store.put]),
        heap,by simpa only [frontier,stop,ite_false] using ports,?_⟩
      intro k h;rw [regs _ h];simp only [fingerSafe,List.mem_cons,not_or] at h;simp [w,v,u,Store.put,h]

def bootCost (left : Bool) := start.cost+unit left+4

theorem finger_run (left : Bool) (tip : Cell) (xs : List Cell) (s : Mem)
    (ls : Links s.heap (field left) (xs.map Cell.addr) .nil) (data : ∀ c∈xs,HasPayload s.heap c)
    (cur : s.reg 22=word xs.head?) (ptr : s.reg 36=.ptr tip.addr) (tipData : HasPayload s.heap tip)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃ t,(finger left).Runs s t (bootCost left+unit left*(crossed left (axis left tip.point) xs).length) s.size ∧
      t.heap=s.heap ∧ positioned t (frontier left (axis left tip.point) xs) ∧ ∀ k,fingerSafe k → t.reg k=s.reg k := by
  cases xs with
  | nil =>
    let t := s.put 23 .nil
    have stop : (Comparison.equal 22 5).target s=some true := by simp [Comparison.target,cur,word,nil_]
    have clear : (assign (.clear 23) : Code).exec s=some t := rfl
    have call := Routine.branch_runs (P:=(assign (.clear 23) : Code).code 5) (Q:=Routine.seq 5 (start.code 5) (fingerLoop left)) stop (Script.sound _ 5 clear).1
    exact ⟨t,call.mono (by simp [crossed,bootCost,assign,Script.cost]) (by simp),rfl,⟨cur,rfl⟩,
      fun k h => Function.update_of_ne (fun eq => h (by simp [eq])) ..⟩
  | cons a as =>
    let a0 := (s.put 30 (.ptr tip.base)).put 30 (.scalar tip.point.1)
    let u := a0.put 37 (.scalar 1)
    have get : (getX 36 30).exec s=some a0 := getX_exec tipData ptr
    have init : start.exec s=some u := by rw [start,Script.exec,get,Option.bind_some];rfl
    have go : (Comparison.equal 22 5).target s=some false := by simp [Comparison.target,cur,word,nil_]
    obtain ⟨t,walk,heap,ports,regs⟩ := finger_loop left tip.point a as u ls data cur rfl nil_ zero rfl
    have run := Routine.branch_runs (P:=(assign (.clear 23) : Code).code 5) (Q:=Routine.seq 5 (start.code 5) (fingerLoop left))
      go (Routine.seq_runs 5 (Script.sound _ 5 init).1 walk)
    refine ⟨t,run.mono (by simp [bootCost,Nat.mul_add];omega) (by simp [u,a0,Store.size,Store.put]),heap,ports,?_⟩
    intro k h;rw [regs _ h];simp only [fingerSafe,List.mem_cons,not_or] at h;simp [u,a0,Store.put,h]

end DCH.Merger.Physical.BridgeCode.RayScan
