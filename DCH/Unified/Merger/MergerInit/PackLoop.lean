module

public import DCH.Unified.Merger.MergerInit.PackMarkers
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Packed

open Machine

def remember := branch 6 7 (lift saveMarker) (lift (Routine.skip 16 10))
def step := seq choose (seq remember (lift (rRead 0 2 0)))
def walk := Machine.loop 0 8 step
def previous (p : Option SymX) (m : Marker) := if accept p m then some m.right else p
def emitted (p : Option SymX) (m : Marker) := if accept p m then marker m else []

variable {s : Mem} {f : Rows 10} {xs : List Cell} {m : Marker} {prev : Option SymX}
    {ms : List Marker} {i : ℕ} {r : Row}

theorem step_runs (a : Out f s xs) (ptr : s.reg 0 = .ptr i) (lk : f.lookup i = some r)
    (o : Gaps.column f (r 3) m.origin) (x : Gaps.column f (r 0) m.left)
    (y : Gaps.column f (r 1) m.right) (old : Selection.Previous f (s.reg 2) prev) :
    ∃ t, Run step s t (symCmpXClock+268) (s.size+6) ∧ Out f t (emitted prev m ++ xs) ∧
      Selection.Previous f (t.reg 2) (previous prev m) ∧ t.reg 0 = r 2 := by
  obtain ⟨u,one,b,h,j,flag⟩ := choose_runs a ptr lk x old
  have act : ∃ v, Run remember u v 253 (u.size+6) ∧ Out f v (emitted prev m ++ xs) ∧
      Selection.Previous f (v.reg 2) (previous prev m) ∧ v.reg 0 = .ptr i := by
    cases e : accept prev m with
    | true =>
      obtain ⟨v,go,c,p,q⟩ := saveMarker_runs b (h.trans ptr) lk o x y
      rw [e] at flag
      refine ⟨_,?_,by simpa [emitted,e] using c,?_,p.trans (h.trans ptr)⟩
      · unfold remember
        apply Run.mono (cond flag (bank go)) le_rfl (by omega)
      simpa [previous,e,Selection.Previous,q] using y
    | false =>
      rw [e] at flag
      refine ⟨u,?_,by simpa [emitted,e] using b,?_,h.trans ptr⟩
      · unfold remember
        apply Run.mono (cond flag (bank (Routine.skip_runs u))) (by decide) (by omega)
      simpa [previous,e,j] using old
  obtain ⟨v,two,c,p,q⟩ := act
  have last := bank (rRead_runs v 0 2 0 q (c.inc _ _ lk))
  have su := one.size
  have sv := two.size
  exact ⟨_,(one.then (two.then last)).mono (by omega) (by omega),c.keep rfl
    (by simp +decide [Store.put]) (by simp +decide [Store.put]),
    by simpa +decide [Store.put] using p,by simp [Store.put]⟩

theorem walk_runs {w : Word} (a : Out f s xs) (hd : s.reg 0 = w)
    (path : Selection.Candidates f w ms) (old : Selection.Previous f (s.reg 2) prev) :
    ∃ t, Run walk s t ((symCmpXClock+270)*ms.length+1) (s.size+6*ms.length) ∧
      Out f t ((greedy prev ms).reverse.flatMap marker ++ xs) := by
  induction path generalizing s xs prev with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
    exact ⟨s,(done (p:=step) (hd.trans a.nil.symm)).mono le_rfl le_rfl,a⟩
  | @cons i r m ms lk o x y _ ih =>
    obtain ⟨u,go,b,p,q⟩ := step_runs a hd lk o x y old
    obtain ⟨t,run,c⟩ := ih b q p
    have ne : s.reg 0 ≠ s.reg 8 := by simp [hd,a.nil]
    have sz := go.size
    rw [List.length_cons,Nat.mul_add _ _ 1,Nat.mul_one]
    refine ⟨_,(more ne go run).mono (by omega) (by omega),?_⟩
    cases e : accept prev m <;> simpa [emitted,previous,greedy,e] using c

def mark := seq (lift (rClear 2)) walk

theorem mark_runs (a : Out f s xs) (path : Selection.Candidates f (s.reg 0) ms) :
    ∃ t, Run mark s t ((symCmpXClock+270)*ms.length+3) (s.size+6*ms.length) ∧
      Out f t ((greedy none ms).reverse.flatMap marker ++ xs) := by
  let u := s.put 2 .nil
  have b : Out f u xs := a.keep rfl (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put])
  obtain ⟨t,go,c⟩ := walk_runs b (prev:=none) (by simp +decide [u,Store.put]) path
    (by simp [u,Store.put,Selection.Previous])
  exact ⟨_,((bank (rClear_runs s 2)).then go).mono (by omega) (max_le (Nat.le_add_right _ _) le_rfl),c⟩

end Packed
end DCH.Unified.Merger.MergerInit
