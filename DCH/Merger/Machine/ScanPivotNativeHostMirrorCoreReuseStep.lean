module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreReuseCompare
import Mathlib.Tactic

/-! Visit one descriptor using its two saved pointers. Tag it with the outcome of the endpoint test and link it into forward order. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def readJudge : Code := .seq (load 149 2 151) <| .seq (load 149 4 154) <| .seq (load 149 5 155) judge
def reuseTest : Code := .branch (.equal 149 5) (set 157 0) (set 157 1)
def reuseBit (w : Word) : Word := .scalar (if w=.nil then 0 else 1)
def markRow : Code := .seq readJudge <| .seq (putField 149 8 156) <| .seq (putField 149 6 150) <|
  .seq (assign (.copy 149 150)) <| .seq (load 149 7 149) reuseTest

theorem read_judge (s : Mem) {a b i p x source}
    (row : Descriptor s.heap (s.reg 149) source a b (.ptr i) x)
    (sample : Sample s.heap i p) :
    ∃t,readJudge.exec s=some t ∧ t.heap=s.heap ∧ t.reg 156=status p x ∧
      ∀i : Reg,i.val<151 → t.reg i=s.reg i := by
  obtain ⟨b,at_,_,y,d⟩ := row.sample
  let u := s.put 151 (.ptr i)
  let v := u.put 154 (.scalar b.y)
  let w := v.put 155 (.scalar b.d)
  have one : (load 149 2 151 : Code).exec s=some u := read_exec row.port row.guard
  have two : (load 149 4 154 : Code).exec u=some v := read_exec row.port y
  have three : (load 149 5 155 : Code).exec v=some w := read_exec row.port d
  obtain ⟨t,step,h,k,rest⟩ := judge_exec w sample at_ rfl rfl rfl
  refine ⟨t,by simp only [readJudge,Script.exec,one,two,three,step,Option.bind_some],h,k,?_⟩
  intro j low
  have diff (l : Reg) (hi : 151≤l.val) : j≠l := fun e => (low.trans_le hi).ne (congrArg Fin.val e)
  exact (rest j (by omega)).trans (by simp [w,v,u,Store.put,diff 151 (by decide),diff 154 (by decide),diff 155 (by decide)])

theorem reuse_test (s : Mem) (none_ : s.reg 5=.nil) :
    reuseTest.exec s=some (s.put 157 (reuseBit (s.reg 149))) := by
  by_cases at_ : s.reg 149=.nil <;>
    simp [reuseTest,reuseBit,Script.exec,Comparison.target,none_,at_,BridgeCode.set,assign,Atom.exec,Assignment.eval]

theorem mark_row (s : Mem) {a b i p x source}
    (row : Descriptor s.heap (s.reg 149) source a b (.ptr i) x)
    (sample : Sample s.heap i p) (none_ : s.reg 5=.nil) :
    ∃t,markRow.exec s=some t ∧ t.heap.keys=s.heap.keys ∧
      read t.heap row.id 8=some (status p x) ∧ read t.heap row.id 6=some (s.reg 150) ∧
      t.reg 149=source ∧ t.reg 150=s.reg 149 ∧ t.reg 157=reuseBit source ∧
      (∀j f,j≠row.id ∨ (f≠6 ∧ f≠8) → read t.heap j f=read s.heap j f) ∧
      ∀j : Reg,j.val<149 → t.reg j=s.reg j := by
  obtain ⟨u,run,h,at_,held⟩ := read_judge s row sample
  let a := row.id
  let v : Mem := {u with heap:=setField u.heap a 8 (u.reg 156)}
  let w : Mem := {v with heap:=setField v.heap a 6 (v.reg 150)}
  let y := w.put 150 (w.reg 149)
  let z := y.put 149 source
  let t := z.put 157 (reuseBit source)
  have ptr : u.reg 149=.ptr a := (held _ (by decide)).trans row.port
  have live : a∈u.heap.keys := h ▸ Retained.read_live row.prev
  have prior : v.heap.keys=u.heap.keys := set_keys ..
  have later : w.heap.keys=v.heap.keys := set_keys ..
  have mid : a∈v.heap.keys := prior ▸ live
  have one : (putField 149 8 156 : Code).exec u=some v := putField_exec ptr live
  have two : (putField 149 6 150 : Code).exec v=some w := putField_exec ptr mid
  have three : (assign (.copy 149 150) : Code).exec w=some y := rfl
  have frame (j f) (off : j≠a ∨ (f≠6 ∧ f≠8)) : read w.heap j f=read s.heap j f := by
    have r : read u.heap j f=read s.heap j f := by rw [h]
    exact (read_set_other _ _ _ _ _ _ (off.imp_right And.left)).trans
      ((read_set_other _ _ _ _ _ _ (off.imp_right And.right)).trans r)
  have kept (j : Reg) (low : j.val<149) : z.reg j=s.reg j := by
    have diff (l : Reg) (hi : 149≤l.val) : j≠l := fun e => (low.trans_le hi).ne (congrArg Fin.val e)
    exact (Function.update_of_ne (diff 149 (by decide)) ..).trans
      ((Function.update_of_ne (diff 150 (by decide)) ..).trans (held j (by omega)))
  have four : (load 149 7 149 : Code).exec y=some z :=
    read_exec ptr ((frame a 7 (.inr (by decide))).trans row.prev)
  have five : reuseTest.exec z=some t := reuse_test z ((kept 5 (by decide)).trans none_)
  refine ⟨t,by simp only [markRow,Script.exec,run,one,two,three,four,five,Option.bind_some],
    later.trans (prior.trans (congrArg Finmap.keys h)),?_,?_,rfl,held _ (by decide),rfl,frame,?_⟩
  · change read w.heap a 8=_
    have ok : read v.heap a 8=some (u.reg 156) := by simp only [v,set_read live,and_self,ite_true]
    exact (read_set_other _ _ _ _ _ _ (.inr (by decide : (8 : Fin 9)≠6))).trans (ok.trans (congrArg some at_))
  · change read w.heap a 6=_
    simp only [w,set_read mid,and_self,ite_true]
    exact congrArg some (held 150 (by decide))
  intro j low
  have ne : j≠157 := by intro eq;subst j;contradiction
  exact (Function.update_of_ne ne ..).trans (kept _ low)

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
