module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreSiteRun
import Mathlib.Tactic

/-! Compare a homogeneous projection with its stationary origin. The three outputs distinguish disappeared sites, retained equality points, and selected points still under the moving roof. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def status (p x : Point) : Word :=
  .scalar (if x.2<p.2 then 0 else if p.2<x.2 then 2 else 1)

def judge : Code :=
  .seq (load 151 4 152) <| .seq (load 151 5 153) <|
  .seq (assign (.arithmetic .mul 154 153 153)) <| .seq (assign (.arithmetic .mul 152 155 152)) <|
  .branch (.less 153 152) (set 156 0) (.branch (.less 152 153) (set 156 2) (set 156 1))

theorem judge_exec (s : Mem) {p x i} {b : RayScan.Homogeneous}
    (sample : Sample s.heap i p) (value : b.At x)
    (station : s.reg 151=.ptr i) (num : s.reg 154=.scalar b.y) (den : s.reg 155=.scalar b.d) :
    ∃t,judge.exec s=some t ∧ t.heap=s.heap ∧ t.reg 156=status p x ∧
      ∀i : Reg,i.val<152 → t.reg i=s.reg i := by
  obtain ⟨a,ha,_,y,d⟩ := sample
  let u := s.put 152 (.scalar a.y)
  let v := u.put 153 (.scalar a.d)
  let w := v.put 153 (.scalar (b.y*a.d))
  let z := w.put 152 (.scalar (a.y*b.d))
  let t := z.put 156 (status p x)
  have one : (load 151 4 152 : Code).exec s=some u := read_exec station y
  have two : (load 151 5 153 : Code).exec u=some v := read_exec station d
  have three : (assign (.arithmetic .mul 154 153 153) : Code).exec v=some w := by
    simp [w,v,u,assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,Function.update,num]
  have four : (assign (.arithmetic .mul 152 155 152) : Code).exec w=some z := by
    simp [z,w,v,u,assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,Function.update,den]
  have lost : (Comparison.less 153 152).target z=some (decide (x.2<p.2)) := by
    simp [Comparison.target,z,w,Store.put,Function.update,ha.2.2,value.2.2,mul_right_comm p.2 a.d b.d,
      mul_lt_mul_iff_left₀ ha.1,mul_lt_mul_iff_left₀ value.1]
  have under : (Comparison.less 152 153).target z=some (decide (p.2<x.2)) := by
    simp [Comparison.target,z,w,Store.put,Function.update,ha.2.2,value.2.2,mul_right_comm p.2 a.d b.d,
      mul_lt_mul_iff_left₀ ha.1,mul_lt_mul_iff_left₀ value.1]
  refine ⟨t,?_,rfl,rfl,?_⟩
  · simp only [judge,Script.exec,one,two,three,four,Option.bind_some,lost,under]
    by_cases lo : x.2<p.2 <;> by_cases hi : p.2<x.2 <;>
      simp [Script.exec,lo,hi,BridgeCode.set,assign,Atom.exec,Assignment.eval,t,status]
  intro i low
  have diff (j : Reg) (hi : 152≤j.val) : i≠j := fun e => (low.trans_le hi).ne (congrArg Fin.val e)
  simp [t,z,w,v,u,Store.put,diff 152 (by decide),diff 153 (by decide),diff 156 (by decide)]

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
