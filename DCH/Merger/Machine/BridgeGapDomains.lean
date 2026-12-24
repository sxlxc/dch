module

public import DCH.Merger.Machine.BridgeGapComplete

/-! Recognize an oriented horizontal gap from the two source headers.
The test keeps the public guard registers, directory heads, and both
retired event streams available for the subsequent dispatch. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.GapBinding
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def detect : Code := .seq gapEnds <| .branch (.equal 42 5) (assign (.clear 18)) <|
  .branch (.equal 43 5) (assign (.clear 18)) <| .seq (getX 42 30) <| .seq (getX 43 31)
  (.branch (.less 30 31) (assign (.copy 42 18)) (assign (.clear 18)))

def domain (xs ys : List Cell) := ∃ a∈xs.getLast?,∃ b∈ys.head?,a.point.1<b.point.1

theorem detect_run {s : Mem} {xs ys : List Cell} {lh rh} (lc : Thread s.heap lh xs) (rc : Thread s.heap rh ys)
    (left : s.reg 16=.ptr lh) (right : s.reg 17=.ptr rh) (null : s.reg 5=.nil) :
    ∃ t,detect.exec s=some t ∧ t.heap=s.heap ∧ (t.reg 18≠.nil ↔ domain xs ys) ∧
      ∀ k : Reg,k∉[18,30,31,42,43] → t.reg k=s.reg k := by
  let u := (s.put 42 (word xs.getLast?)).put 43 (word ys.head?)
  have read_ : gapEnds.exec s=some u := endpoint_words lc rc left right
  have held (k : Reg) (n : k≠42) (m : k≠43) : u.reg k=s.reg k := (Function.update_of_ne m ..).trans (Function.update_of_ne n ..)
  have end_ (m : ¬domain xs ys) (run : detect.exec s=some (u.put 18 .nil)) :
      ∃ t,detect.exec s=some t ∧ t.heap=s.heap ∧ (t.reg 18≠.nil ↔ domain xs ys) ∧
        ∀ k : Reg,k∉[18,30,31,42,43] → t.reg k=s.reg k := by
    refine ⟨u.put 18 .nil,run,rfl,by simp [Store.put,m],?_⟩
    intro k n;simp only [List.mem_cons,not_or] at n;exact (Function.update_of_ne n.1 ..).trans (held k n.2.2.2.1 n.2.2.2.2.1)
  cases x : xs.getLast? with
  | none =>
    apply end_ (by simp [domain,x])
    simp [detect,Script.exec,read_,Comparison.target,u,Store.put,x,word,null,assign,Atom.exec,Assignment.eval]
  | some a =>
    cases y : ys.head? with
    | none =>
      apply end_ (by simp [domain,y])
      simp [detect,Script.exec,read_,Comparison.target,u,Store.put,x,y,word,null,assign,Atom.exec,Assignment.eval]
    | some b =>
      let v := (u.put 30 (.ptr a.base)).put 30 (.scalar a.point.1)
      let w := (v.put 31 (.ptr b.base)).put 31 (.scalar b.point.1)
      let t := w.put 18 (if a.point.1<b.point.1 then .ptr a.addr else .nil)
      have pa : u.reg 42=.ptr a.addr := by simp [u,Store.put,x,word]
      have pb : u.reg 43=.ptr b.addr := by simp [u,Store.put,y,word]
      have ra : (getX 42 30).exec u=some v := getX_exec (Chain.hasPayload lc.cells (List.mem_of_mem_getLast? x)) pa
      have rb : (getX 43 31).exec v=some w := getX_exec (Chain.hasPayload rc.cells (List.mem_of_mem_head? y)) pb
      have run : detect.exec s=some t := by
        have no := (held 5 (by decide) (by decide)).trans null
        have wa : w.reg 42=.ptr a.addr := pa
        by_cases ab : a.point.1<b.point.1 <;>
          simp [detect,Script.exec,read_,Comparison.target,pa,pb,no,ra,rb,show w.reg 30=.scalar a.point.1 from rfl,
            show w.reg 31=.scalar b.point.1 from rfl,ab,assign,Atom.exec,Assignment.eval,wa,t]
      refine ⟨t,run,rfl,?_,?_⟩
      · by_cases ab : a.point.1<b.point.1 <;> simp [domain,x,y,t,Store.put,ab]
      · intro k n;simp only [List.mem_cons,not_or] at n;simp [t,w,v,u,Store.put,n]

end DCH.Merger.Physical.BridgeCode.GapBinding
