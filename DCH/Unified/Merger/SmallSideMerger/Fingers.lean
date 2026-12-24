module

public import DCH.Unified.Merger.SmallSideMerger.Sweep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine
open FingerTree24Mut (Step)
open scoped Classical


open ScanSafety

structure Pair where
  left : Word
  right : Word
  twin : Word

def stopAt (c : Cell) (prev : Word) (x : Cell) : Pair :=
  ⟨if c.point.1 < x.point.1 then prev else .ptr x.addr,
    .ptr x.addr, if c.base = x.base then .ptr x.addr else .nil⟩

def near (c : Cell) (prev : Word) : List Cell → Pair
  | [] => ⟨prev,.nil,.nil⟩
  | x::xs => if x.point.1 < c.point.1 then near c (.ptr x.addr) xs else stopAt c prev x

def fingers (short partner : List Cell) : Pair :=
  match short with
  | [] => ⟨.nil,.nil,.nil⟩
  | c::_ => near c .nil partner

theorem fingers_safe {h : Rows 10} {xs : List Cell} (short : List Cell)
    (src : Copy.Source h (.report 1) xs) :
    let a := fingers short xs
    Ref h.keys a.left ∧ Ref h.keys a.right ∧ Ref h.keys a.twin := by
  have nil : Ref h.keys .nil := by simp [Ref]
  cases short with
  | nil => exact ⟨nil,nil,nil⟩
  | cons c _ =>
    suffices ∀ w, Ref h.keys w → Ref h.keys (near c w xs).left ∧
        Ref h.keys (near c w xs).right ∧ Ref h.keys (near c w xs).twin from this _ nil
    induction xs with
    | nil => exact fun _ p => ⟨p,nil,nil⟩
    | cons x xs ih =>
      intro w hw
      have ptr : Ref h.keys (.ptr x.addr) := head_ref src
      rw [near]
      split
      · exact ih src.2.2 _ ptr
      simp only [stopAt]
      split_ifs <;> exact ⟨by assumption,ptr,by assumption⟩

def seekStep : Step 16 10 := .seqList [
  .read 10 0 14,.read 14 0 15,
  .ifLt 15 12 (.seq (.copy 10 5) (.read 10 1 10))
    (.seqList [.ifLt 12 15 .skip (.copy 10 5),.copy 10 6,
      .ifEq 13 14 (.copy 10 7) .skip,.clear 10])]

def seek : CertRefine.Program := repeatWhileNeq 10 8 8 (seekStep.toRoutine 8)

def Found (t : Mem) (a : Pair) :=
  t.reg 5 = a.left ∧ t.reg 6 = a.right ∧ t.reg 7 = a.twin

def Saved (s t : Mem) := ∀ i : Fin 16, i.val ≤ 4 ∨ i = 8 ∨ i = 9 ∨ i = 11 → t.reg i = s.reg i

def Readable (h : Rows 10) (x : Cell) := ∃ v, h.lookup x.base = some v ∧
  v 0 = .scalar x.point.1

variable {s : Mem} {c x : Cell} {xs : List Cell} {r v : Row}

theorem seek_stop (cur : s.reg 10 = .ptr x.addr) (lk : s.heap.lookup x.addr = some r)
    (b : r 0 = .ptr x.base) (rd : s.heap.lookup x.base = some v) (a : v 0 = .scalar x.point.1)
    (col : s.reg 12 = .scalar c.point.1) (base : s.reg 13 = .ptr c.base)
    (nil : s.reg 8 = .nil) (empty : s.reg 7 = .nil) (ge : ¬ x.point.1 < c.point.1) :
    ∃ t, (seekStep.toRoutine 8).Runs s t 20 s.size ∧ t.heap = s.heap ∧
      t.reg 10 = t.reg 8 ∧ Found t (stopAt c (s.reg 5) x) ∧ Saved s t := by
  let u := (s.put 14 (.ptr x.base)).put 15 (.scalar x.point.1)
  let w := if c.point.1 < x.point.1 then u else u.put 5 (.ptr x.addr)
  let y := w.put 6 (.ptr x.addr)
  let t := (if c.base = x.base then y.put 7 (.ptr x.addr) else y).put 10 .nil
  have ev : seekStep.exec s = some t := by
    by_cases l : c.point.1 < x.point.1 <;> by_cases e : c.base = x.base <;>
      simp +decide [seekStep,Step.seqList,Step.exec,Store.put,t,y,w,u,cur,lk,b,rd,a,col,base,ge,l,e]
  have run : (seekStep.toRoutine 8).Runs s t 20 s.size :=
    (Step.sound _ _ ev).1.mono (by decide) le_rfl
  refine ⟨t,run,?_,?_,?_,?_⟩
  · simp only [t,y,w,u];split_ifs <;> rfl
  · simp only [t,y,w,u];split_ifs <;> simp +decide [Store.put,nil]
  · simp only [Found,t,y,w,u,stopAt];split_ifs <;> simp +decide [Store.put,empty]
  intro i hi
  have ne : i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 10 ∧ i ≠ 14 ∧ i ≠ 15 := by omega
  simp only [t,y,w,u]
  split_ifs <;> simp [Store.put,ne.1,ne.2.1,ne.2.2.1,ne.2.2.2.1,ne.2.2.2.2.1,ne.2.2.2.2.2]

end DCH.Unified.Merger.SmallSideMerger
