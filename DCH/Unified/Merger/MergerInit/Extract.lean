module

public import DCH.Unified.Merger.MergerInit.Native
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

open Packed
variable {s t u : S} {f : Rows 10}
def Keep (s t : S) := ∀ i : R, (1 ≤ i.val ∧ i.val ≤ 8) ∨ (16 ≤ i.val ∧ i ≠ 25) → t.reg i = s.reg i
theorem Keep.trans (a : Keep s t) (b : Keep t u) : Keep s u :=
  fun i m => (b i m).trans (a i m)

def pt (s : S) (i : R) (p : TaggedPoint) := Machine.point s.g (s.reg i) p
theorem pt.move {i j p} (x : pt s i p) (inc : HeapSub s.g t.g) (e : t.reg j = s.reg i) :
    pt t j p := by
  obtain ⟨l,a,r,b,c⟩ := x;exact ⟨l,e.trans a,r,inc _ _ b,c⟩
theorem pt.valid {i p} (x : pt s i p) : Valid s.g (s.reg i) := by
  obtain ⟨l,a,r,b,_⟩ := x
  intro j e;obtain rfl := Word.ptr.inj (a.symm.trans e)
  exact Finmap.mem_of_lookup_eq_some b

def typed (p : TaggedPoint) (w : Word) : Row :=
  Function.update (directoryRow (.scalar p.pt.1) (.scalar p.pt.2) (.scalar p.tag.code)) 9 w

def pull (x y z : Fin 10) : Op := .seqList [
  .read 0 x 9,.read 0 y 14,.read 0 z 15,.copy 12 13,.copy 11 12,.copy 10 11,
  .alloc 10,.write 10 0 9,.write 10 1 14,.write 10 2 15,.write 10 9 25,.copy 10 25]

def fresh (s : S) (f : Rows 10) := (s.mem f).heap.keys.sup Nat.succ
theorem new (s : S) (f : Rows 10) : fresh s f ∉ (s.mem f).heap := fresh_notMem_heap _
theorem newG (s : S) (f : Rows 10) : fresh s f ∉ s.g :=
  fun m => new s f (Finmap.mem_union.mpr (.inl m))
theorem newF (s : S) (f : Rows 10) : fresh s f ∉ f :=
  fun m => new s f (Finmap.mem_union.mpr (.inr m))

theorem auxHeads {i : ℕ} (save : ∀ j : R, 16 ≤ j.val → j ≠ 25 → t.reg j = s.reg j)
    (set : t.reg 25 = .ptr i) : hdr t = Function.update (hdr s) 9 (.ptr i) := by
  funext j
  by_cases e : j = 9
  · subst j;rw [Function.update_self];exact set
  rw [Function.update_of_ne e]
  exact save _ (by simp [port]) (by simp [port,Fin.ext_iff] at e ⊢;omega)

structure Shift (s t : S) (p : TaggedPoint) : Prop where
  keep : Keep s t
  zero : t.reg 0 = s.reg 0
  point : pt t 10 p
  a : t.reg 11 = s.reg 10
  b : t.reg 12 = s.reg 11
  c : t.reg 13 = s.reg 12

theorem pull_runs {i : ℕ} {r : Row} (ok : Good f s) (head : s.reg 0 = .ptr i)
    (lk : f.lookup i = some r) (x y z : Fin 10) (p : TaggedPoint)
    (a : r x = .scalar p.pt.1) (b : r y = .scalar p.pt.2) (c : r z = .scalar p.tag.code) :
    ∃ t, Run f ((pull x y z).toRoutine 8) s t 23 1 ∧ Shift s t p := by
  let j := fresh s f
  let q := typed p (s.reg 25)
  let v := (((((s.put 9 (r x)).put 14 (r y)).put 15 (r z)).put 13 (s.reg 12)).put 12 (s.reg 11)).put 11 (s.reg 10)
  let t : S := ⟨((v.put 10 (.ptr j)).put 25 (.ptr j)).reg,s.g.insert j q⟩
  have ev : (pull x y z).exec (s.mem f) = some (t.mem f) := by
    have l : (s.g ∪ f).lookup i = some r := ok.read _ _ lk
    simp +decide [pull,Step.seqList,Step.exec,S.mem,Store.put,t,v,S.put,head,l,q,typed,
      directoryRow,a,b,c,j,fresh]
    exact rows_insert_union (newF s f)
  have keep : Keep s t := by
    intro k m
    have ne : k ≠ 9 ∧ k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 ∧ k ≠ 25 := by simp [Fin.ext_iff] at m ⊢;omega
    simp [t,v,S.put,ne]
  have safe : ∀ k, Valid s.g (q k) := by
    have z : Valid s.g (s.reg 25) := ok.head (a:=9) (b:=9) (by decide)
    intro k;fin_cases k <;> simp [q,typed,directoryRow,Valid];exact z
  have good : Good f t := ok.push (a:=9) (b:=9) (v:=q) (by decide) (new s f)
    (by simp [q,typed];rfl) safe rfl
    (auxHeads (fun i l h => keep i (.inr ⟨l,h⟩)) (by simp [t,S.put,j])) (keep _ (by decide))
  refine ⟨t,⟨(Step.sound _ _ ev).1,good,Selection.grow (newG s f)⟩,keep,?_,
    ⟨j,?_,q,Finmap.lookup_insert _,?_⟩,?_,?_,?_⟩
  all_goals simp +decide [t,v,S.put,q,typed,directoryRow]

end Native
end DCH.Unified.Merger.MergerInit
