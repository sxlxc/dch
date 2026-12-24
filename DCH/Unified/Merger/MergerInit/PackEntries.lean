module

public import DCH.Unified.Merger.MergerInit.PackColumn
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

open Gaps

def grab (k : ℕ) (i : Fin 10) : CertRefine.Program := .seq 8 (rRead 2 i 3) (encodeX k)
def both (k : ℕ) : CertRefine.Program :=
  .seq 8 (grab (k+1) 1) (.seq 8 (grab k 0) (rRead 2 2 2))

variable {f : Rows 10} {s : Mem} {xs : List Cell} {i : ℕ} {r : Row}

theorem grab_runs (a : Out f s xs) (p : s.reg 2 = .ptr i) (lk : f.lookup i = some r)
    (k : ℕ) (j : Fin 10) {x : SymX} (col : Gaps.column f (r j) x) :
    ∃ t, (grab k j).Runs s t 82 (s.size+2) ∧ Out f t (column k x ++ xs) ∧
      t.reg 0 = s.reg 0 ∧ t.reg 2 = s.reg 2 := by
  have rd := rRead_runs s 2 j 3 p (a.inc _ _ lk)
  let u := s.put 3 (r j)
  have b : Out f u xs := a.keep rfl (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put])
  obtain ⟨t,go,out,save⟩ := encodeX_runs b k (x:=x) (by simpa [u,Store.put] using col)
  exact ⟨t,(Routine.seq_runs 8 rd go).mono le_rfl (max_le (Nat.le_add_right s.size 2) le_rfl),out,
    save.zero.trans (by simp +decide [u,Store.put]),save.two.trans (by simp +decide [u,Store.put])⟩

theorem both_runs (a : Out f s xs) (p : s.reg 2 = .ptr i) (lk : f.lookup i = some r)
    (k : ℕ) {x y : SymX} (lo : Gaps.column f (r 0) x) (hi : Gaps.column f (r 1) y) :
    ∃ t, (both k).Runs s t 167 (s.size+4) ∧ Out f t ((column k x ++ column (k+1) y) ++ xs) ∧
      t.reg 0 = s.reg 0 ∧ t.reg 2 = r 2 := by
  obtain ⟨u,one,b,h,j⟩ := grab_runs a p lk (k+1) 1 hi
  obtain ⟨v,two,c,h',j'⟩ := grab_runs b (j.trans p) lk k 0 lo
  have last := rRead_runs v 2 2 2 (j'.trans (j.trans p)) (c.inc _ _ lk)
  have su := one.output_size
  have sv := two.output_size
  rw [List.append_assoc]
  exact ⟨_,(Routine.seq_runs 8 one (Routine.seq_runs 8 two last)).mono le_rfl (by omega),
    c.keep rfl (by simp +decide [Store.put]) (by simp +decide [Store.put]),
    by simp +decide [Store.put,h',h],by simp [Store.put]⟩

inductive Back (f : Rows 10) : Word → List Exit → Word → Prop
  | nil (w) : Back f w [] w
  | step {i r x y p xs} (prev : Back f p xs (r 2)) (lk : f.lookup i = some r)
      (lo : Gaps.column f (r 0) x) (hi : Gaps.column f (r 1) y) :
      Back f p (xs ++ [(x,y)]) (.ptr i)

theorem backwards {u v : Word} {es : List Exit} (a : Entries f u es v) : Back f u es v := by
  suffices h : ∀ {w ds}, Back f w ds u → Back f w (ds ++ es) v by
    simpa using h (.nil u)
  induction a with
  | nil => intro w ds b;simpa using b
  | cons lk l r x y _ ih =>
    intro w ds b
    simpa using ih (.step b lk ⟨_,l,x⟩ ⟨_,r,y⟩)

def entries : CertRefine.Program := repeatWhileNeq 2 8 8 (both 2)

theorem entries_runs {es : List Exit} {w : Word} (a : Out f s xs) (p : s.reg 2 = w)
    (b : Back f .nil es w) :
    ∃ t, entries.Runs s t (169*es.length+1) (s.size+4*es.length) ∧
      Out f t (es.flatMap exit ++ xs) ∧ t.reg 0 = s.reg 0 := by
  generalize start : (Word.nil) = init at b
  induction b generalizing s xs with
  | nil =>
    rw [← start] at p
    exact ⟨s,(whileNeq_done (p.trans a.nil.symm)).mono le_rfl le_rfl,a,rfl⟩
  | @step i r x y pre es _ lk l h ih =>
    obtain ⟨u,go,out,zero,e⟩ := both_runs a p lk 2 l h
    obtain ⟨t,run,z,k⟩ := ih out e start
    have ne : s.reg 2 ≠ s.reg 8 := by simp [p,a.nil]
    have sz := go.output_size
    simp only [List.length_append,List.length_singleton]
    refine ⟨_,(whileNeq_step ne go run).mono (by omega) (by omega),?_,k.trans zero⟩
    simpa only [List.flatMap_append,List.flatMap_singleton,List.append_assoc,exit] using z

end Packed
end DCH.Unified.Merger.MergerInit
