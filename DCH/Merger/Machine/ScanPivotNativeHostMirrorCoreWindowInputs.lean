module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowLoop
import Mathlib.Tactic

/-! Load homogeneous thresholds from the two selected guards, reusing the two saved clipped wing pointers. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def prepare : Code :=
  .seq (load 60 3 179) <| .seq (load 60 5 181) <|
    .seq (load 61 3 180) <| .seq (load 61 5 182) <|
    .seq (assign (.copy 147 173)) (assign (.copy 148 174))

theorem prepare_exec (s : Mem) {i j l r}
    (first : s.reg 60=.ptr i) (last : s.reg 61=.ptr j)
    (left : Column s.heap i l) (right : Column s.heap j r) :
    ∃t,prepare.exec s=some t ∧ t.heap=s.heap ∧ t.reg 173=s.reg 147 ∧ t.reg 174=s.reg 148 ∧
      (∃a : ℝ,0<a ∧ t.reg 179=.scalar (l.1*a) ∧ t.reg 181=.scalar a) ∧
      (∃b : ℝ,0<b ∧ t.reg 180=.scalar (r.1*b) ∧ t.reg 182=.scalar b) ∧
      ∀k : Reg,k.val<173 → t.reg k=s.reg k := by
  obtain ⟨a,pos,num,den⟩ := left
  obtain ⟨b,good,high,base⟩ := right
  let u := s.put 179 (.scalar (l.1*a))
  let v := u.put 181 (.scalar a)
  let w := v.put 180 (.scalar (r.1*b))
  let z := w.put 182 (.scalar b)
  let t := (z.put 173 (s.reg 147)).put 174 (s.reg 148)
  have one : (load 60 3 179 : Code).exec s=some u := read_exec first num
  have two : (load 60 5 181 : Code).exec u=some v := read_exec (by simpa [u,Store.put,Function.update] using first) den
  have three : (load 61 3 180 : Code).exec v=some w := read_exec (by simpa [v,u,Store.put,Function.update] using last) high
  have four : (load 61 5 182 : Code).exec w=some z := read_exec (by simpa [w,v,u,Store.put,Function.update] using last) base
  refine ⟨t,?_,rfl,rfl,rfl,⟨a,pos,rfl,rfl⟩,⟨b,good,rfl,rfl⟩,?_⟩
  · simp only [prepare,Script.exec,one,two,three,four,Option.bind_some];rfl
  intro k low
  have diff (j : Reg) (hi : 173≤j.val) : k≠j := fun e => (low.trans_le hi).ne (congrArg Fin.val e)
  simp [t,z,w,v,u,Store.put,diff 173 (by decide),diff 174 (by decide),diff 179 (by decide),
    diff 180 (by decide),diff 181 (by decide),diff 182 (by decide)]

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
