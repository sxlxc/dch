module

public import DCH.Unified.Merger.MergerInit.Unpack
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Native

open Packed Gaps
variable {s t u : S} {f : Rows 10} {xs : List Packed.Cell}

def Top (s t : S) := ∀ i : R, 16 ≤ i.val → i ≠ 25 → t.reg i = s.reg i
def Spare (s t : S) := ∀ i : R, 1 ≤ i.val → i.val ≤ 3 → t.reg i = s.reg i
theorem Top.trans (a : Top s t) (b : Top t u) : Top s u :=
  fun i l n => (b i l n).trans (a i l n)
theorem Spare.trans (a : Spare s t) (b : Spare t u) : Spare s u :=
  fun i l n => (b i l n).trans (a i l n)
theorem Keep.top (x : Keep s t) : Top s t := fun i l n => x i (.inr ⟨l,n⟩)
theorem Keep.spare (x : Keep s t) : Spare s t := fun i l n => x i (.inl ⟨l,by omega⟩)

def high (k : ℕ) : List Packed.Cell → Bool
  | [] => false
  | c::_ => decide (k ≤ c.kind)

def look (k : ℕ) : Op := .ifEq 0 8 (.clear 7)
  (.seqList [.read 0 0 9,.const k 15,.ifLt 9 15 (.clear 7) (.copy 0 7)])

def Flag (s : S) (k : ℕ) (xs : List Packed.Cell) := s.reg 7 ≠ s.reg 8 ↔ high k xs = true

theorem look_runs (a : Good f s) (k : ℕ) (b : Reads f (s.reg 0) xs) :
    ∃ t, Run f ((look k).toRoutine 8) s t 7 0 ∧ Top s t ∧ Spare s t ∧
      t.reg 0 = s.reg 0 ∧ Flag t k xs ∧ t.g = s.g ∧ t.reg 25 = s.reg 25 := by
  cases xs with
  | nil =>
    have eq : s.reg 0 = .nil := by generalize s.reg 0 = w at b ⊢;cases b;rfl
    let t := s.put 7 .nil
    have ev : (look k).exec (s.mem f) = some (t.mem f) := by
      simp [look,Step.exec,S.mem,t,Store.put,S.put,eq,a.nil]
    refine ⟨_,⟨(Step.sound _ _ ev).1,a.put _ _ (by decide) (by decide),fun _ _ => id⟩,?_,?_,?_,?_,rfl,by simp +decide [t,S.put]⟩
    · intro i l _;exact Function.update_of_ne (by intro e;subst i;revert l;decide) _ _
    · intro i _ l;exact Function.update_of_ne (by intro e;subst i;revert l;decide) _ _
    all_goals simp +decide [t,S.put,Flag,high,a.nil]
  | cons c cs =>
    obtain ⟨i,w,h,l,_⟩ := fetch b
    let r := if c.kind < k then Word.nil else Word.ptr i
    let t := ((s.put 9 (.scalar c.kind)).put 15 (.scalar k)).put 7 r
    have lk : (s.g ∪ f).lookup i = _ := a.read _ _ l
    have ev : (look k).exec (s.mem f) = some (t.mem f) := by
      by_cases e : c.kind < k <;>
        simp +decide [look,Step.seqList,Step.exec,S.mem,t,Store.put,S.put,h,a.nil,lk,Packed.row,r,e]
    refine ⟨t,⟨(Step.sound _ _ ev).1,((a.put _ _ (by decide) (by decide)).put _ _
      (by decide) (by decide)).put _ _ (by decide) (by decide),fun _ _ => id⟩,?_,?_,?_,?_,rfl,by simp +decide [t,S.put]⟩
    · intro j m _
      have ne : j ≠ 7 ∧ j ≠ 9 ∧ j ≠ 15 := by simp [Fin.ext_iff];omega
      simp [t,S.put,ne]
    · intro j _ m
      have ne : j ≠ 7 ∧ j ≠ 9 ∧ j ≠ 15 := by simp [Fin.ext_iff];omega
      simp [t,S.put,ne]
    · simp +decide [t,S.put]
    by_cases e : c.kind < k <;> simp +decide [t,S.put,Flag,high,a.nil,r,e,not_le.mpr,le_of_not_gt]

theorem colValid {g w x} (a : Gaps.column g w x) : Valid g w := by
  obtain ⟨i,e,b⟩ := a
  intro j h;obtain rfl := Word.ptr.inj (e.symm.trans h)
  cases x
  · obtain ⟨_,_,l,_⟩ := b;exact Finmap.mem_of_lookup_eq_some l
  obtain ⟨_,_,_,_,_,l,_⟩ := b;exact Finmap.mem_of_lookup_eq_some l

theorem entValid {g w es} (a : Entries g .nil es w) : Valid g w := by
  have more {v w es} (b : Entries g v es w) (x : Valid g v) : Valid g w := by
    induction b with
    | nil => exact x
    | cons lk _ _ _ _ _ ih =>
      apply ih;intro i e;cases e;exact Finmap.mem_of_lookup_eq_some lk
  exact more a (by simp [Valid])

end Native
end DCH.Unified.Merger.MergerInit
