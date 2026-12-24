module

public import DCH.Merger.Machine.BridgeRayGeometry

/-! Test the endpoint height on the open bracket using the orientation
determinant. The endpoint and both supporting-shell registers survive
the test for the ensuing ray bridge search. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice CertificateDifference
open scoped Classical

def triple (a b c : Cell) : Fin 6→Cell := ![a,b,c,c,c,c]
def arguments : Code := ops [.assignment (.copy 22 10),.assignment (.copy 23 11),.assignment (.copy 36 12),
  .assignment (.copy 36 13),.assignment (.copy 36 14),.assignment (.copy 36 15),.assignment (.constant 0 4)]

def test : Code := .seq arguments <| .seq sample <| .seq (evaluation (cross px qx lp) 30) <|
  .branch (.less 19 30) (assign (.copy 22 18)) (assign (.clear 18))

def triSafe (k : Reg) := k.val<40 ∧ k∉[4,10,11,12,13,14,15,18,30]

theorem test_exec (s : Mem) (a b c : Cell) (pa : s.reg 22=.ptr a.addr) (pb : s.reg 23=.ptr b.addr)
    (pc : s.reg 36=.ptr c.addr) (av : HasPayload s.heap a) (bv : HasPayload s.heap b) (cv : HasPayload s.heap c)
    (zero : s.reg 19=.scalar 0) :
    ∃ t,test.exec s=some t ∧ t.heap=s.heap ∧ t.reg 18=(if above a b c then .ptr a.addr else .nil) ∧
      ∀ k,triSafe k → t.reg k=s.reg k := by
  let a0 := ((s.put 10 (.ptr a.addr)).put 11 (.ptr b.addr)).put 12 (.ptr c.addr)
  let u := (((a0.put 13 (.ptr c.addr)).put 14 (.ptr c.addr)).put 15 (.ptr c.addr)).put 4 (.scalar 0)
  have args : arguments.exec s=some u := by simp [arguments,u,a0,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,pa,pb,pc]
  have loaded : Cursors (triple a b c) 0 u := ⟨by norm_num [u,Store.put],fun i => by fin_cases i <;> rfl⟩
  have typed (i : Fin 6) : HasPayload u.heap (triple a b c i) := by fin_cases i <;> first | exact av | exact bv | exact cv
  obtain ⟨v,sampled,vh,vr,cert⟩ := sample_all _ 0 u typed loaded
  obtain ⟨w,op,wh,_,result,wr⟩ := evaluation_exec (cross px qx lp) (by decide) 30 (by decide) cert
  have sign : w.reg 30=.scalar (orient a.point b.point c.point) := result
  have keep (k : Reg) (low : k.val<40) (avoid : k∉[4,10,11,12,13,14,15,30]) : w.reg k=s.reg k := by
    simp only [List.mem_cons,not_or] at avoid
    rw [wr k low (by tauto),vr k low];simp [u,a0,Store.put,avoid]
  have z := (keep 19 (by decide) (by decide)).trans zero
  have obj := (keep 22 (by decide) (by decide)).trans pa
  let t := w.put 18 (if above a b c then .ptr a.addr else .nil)
  have last : (Script.branch (.less 19 30) (assign (.copy 22 18)) (assign (.clear 18)) : Code).exec w=some t := by
    by_cases pos : 0<orient a.point b.point c.point <;> simp [Script.exec,Comparison.target,z,sign,assign,Atom.exec,Assignment.eval,t,above,obj,pos]
  refine ⟨t,by simp only [test,Script.exec,args,Option.bind_some,sampled,op];exact last,wh.trans vh,rfl,?_⟩
  intro k h;obtain ⟨low,avoid⟩ := h
  simp only [List.mem_cons,not_or] at avoid
  exact (Function.update_of_ne (by tauto : k≠18) ..).trans (keep k low (by simp only [List.mem_cons,not_or];tauto))

end DCH.Merger.Physical.BridgeCode.RayScan
