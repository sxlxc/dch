module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowFinger
import Mathlib.Tactic

/-! Use the old marker entry to read the retired column and find the two adjacent samples on the newly stitched roof. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

open Reestablish

def pivotInput (s : Mem) (d : Bool) (x : ℝ) : Prop :=
  ∃i j k,s.reg 49=.ptr i ∧ read s.heap i 8=some (.ptr j) ∧ read s.heap j (sourceField d)=some (.ptr k) ∧
    read s.heap k 0=some (.scalar x)

def beginCursor (d : Bool) : Code := .seq (load 49 8 180) <|
  .seq (load 180 (sourceField d) 180) <| .seq (load 180 0 180) <|
  .seq (set 182 1) (load 147 6 174)
def endCursor : Code := .seq (load 174 1 147) (assign (.copy 174 148))
def pivotCursor (d : Bool) := Routine.seq 5 ((beginCursor d).code 5)
  (.seq 5 (seek true) (endCursor.code 5))

theorem begin_cursor (s : Mem) {d x} (source : pivotInput s d x)
    {w i} (ptr : s.reg 147=.ptr i) (next : read s.heap i 6=some w) :
    ∃v,(beginCursor d).exec s=some v ∧ v.heap=s.heap ∧ v.reg 180=.scalar x ∧ v.reg 182=.scalar 1 ∧
      v.reg 174=w ∧ ∀k : Reg,k.val<173 → v.reg k=s.reg k := by
  obtain ⟨_,b,r,at_,edge,entry,col⟩ := source
  let a := s.put 180 (.ptr b)
  let c := a.put 180 (.ptr r)
  let u := c.put 180 (.scalar x)
  let v := u.put 182 (.scalar 1)
  have one : (load 49 8 180 : Code).exec s=some a := read_exec at_ edge
  have two : (load 180 (sourceField d) 180 : Code).exec a=some c :=
    read_exec (by simp [a,Store.put]) entry
  have three : (load 180 0 180 : Code).exec c=some u := read_exec (by simp [c,Store.put]) col
  have four : (set 182 1 : Code).exec u=some v := rfl
  have five : (load 147 6 174 : Code).exec v=some (v.put 174 w) :=
    read_exec (by simpa [v,u,c,a,Store.put,Function.update] using ptr) next
  refine ⟨v.put 174 w,?_,rfl,rfl,rfl,rfl,?_⟩
  · simp only [beginCursor,Script.exec,one,two,three,four,five,Option.bind_some]
  intro k low
  have diff (j : Reg) (hi : 173≤j.val) : k≠j := fun e => (low.trans_le hi).ne (congrArg Fin.val e)
  simp [v,u,c,a,Store.put,diff 174 (by decide),diff 180 (by decide),diff 182 (by decide)]

theorem end_cursor (s : Mem) {i w} (ptr : s.reg 174=.ptr i) (prev : read s.heap i 1=some w) :
    ∃v,endCursor.exec s=some v ∧ v.heap=s.heap ∧ v.reg 147=w ∧ v.reg 148=s.reg 174 ∧
      ∀k : Reg,k.val<147 → v.reg k=s.reg k := by
  have one : (load 174 1 147 : Code).exec s=some (s.put 147 w) := read_exec ptr prev
  refine ⟨(s.put 147 w).put 148 (s.reg 174),?_,rfl,rfl,rfl,?_⟩
  · simp only [endCursor,Script.exec,one,Option.bind_some];rfl
  intro k low
  have diff (j : Reg) (hi : 147≤j.val) : k≠j := fun e => (low.trans_le hi).ne (congrArg Fin.val e)
  simp [Store.put,diff 147 (by decide),diff 148 (by decide)]

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
