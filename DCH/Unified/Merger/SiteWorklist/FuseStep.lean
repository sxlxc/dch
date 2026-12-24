module

public import DCH.Unified.Merger.SiteWorklist.FuseLayout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Fusion

def splice : Micro := .seqList [
  .read 34 2 9,.read 34 0 10,.free 34,.write 32 2 9,.copy 10 34]

def fold : Micro := .seqList [
  .read 32 0 6,.read 32 2 7,
  .ifEq 7 33 (.ifEq 34 33 .skip (.seq (.read 34 1 8) (.ifEq 8 33 splice .skip))) .skip,
  .write 32 0 34,.copy 32 34,.copy 6 32]

variable {s : State} {f h : Rows 10} {i : ℕ} {w : Word} {x : Span} {xs : List Span}

theorem fold_keep (cur : s.reg 32 = .ptr i) (nil : s.reg 33 = .nil)
    (heap : s.heap = h.insert i (x.row w)) (fresh : i ∉ h)
    (acc : Link f (s.reg 34) xs h) :
    ∃ t, (fold.toRoutine 33).Runs s t fold.cost s.size ∧ t.reg 32 = w ∧
      t.reg 33 = .nil ∧ t.reg 35 = s.reg 35 ∧ Link f (t.reg 34) (put x xs) t.heap := by
  suffices ∃ t, fold.exec s = some t ∧ t.reg 32 = w ∧
      t.reg 33 = .nil ∧ t.reg 35 = s.reg 35 ∧ Link f (t.reg 34) (put x xs) t.heap by
    obtain ⟨t,ev,m⟩ := this
    exact ⟨t,(Step.sound _ _ ev).1,m⟩
  generalize top : s.reg 34 = q at acc
  cases acc with
  | nil =>
    have eq : Function.update (x.row w) 0 .nil = x.row .nil := by
      funext k;fin_cases k <;> simp [Span.row]
    have l : (x.row w) 0 = w := rfl
    simp +decide [fold,Step.seqList,Step.exec,Store.put,cur,heap,top,nil,l,eq,put]
    exact .cons .nil fresh
  | @cons j next y ys g tail n =>
    rw [Finmap.mem_insert,not_or] at fresh
    have lk : s.heap.lookup j = some (y.row next) := by
      rw [heap,Finmap.lookup_insert_of_ne _ (Ne.symm fresh.1),Finmap.lookup_insert]
    have rd : s.heap.lookup i = some (x.row w) := by rw [heap,Finmap.lookup_insert]
    have e : (x.row w) 0 = w := rfl
    have a : (x.row w) 2 = x.right := rfl
    have b : (y.row next) 1 = y.left := rfl
    by_cases test : x.right = .nil ∧ y.left = .nil
    · have e₁ : (y.row next) 0 = next := rfl
      have e₂ : (y.row next) 2 = y.right := rfl
      have del : s.heap.erase j = g.insert i (x.row w) := by
        rw [heap,Finmap.insert_insert_of_ne _ (Ne.symm fresh.1),erase (by simp [n,Ne.symm fresh.1])]
      have eq : Function.update (Function.update (x.row w) 2 y.right) 0 next =
          (Span.mk x.left y.right x.handle).row next := by
        funext k;fin_cases k <;> simp [Span.row]
      simp +decide [fold,Step.seqList,Step.exec,Store.put,cur,rd,top,nil,e,a,b,test.1,test.2,
        lk,splice,Finmap.mem_of_lookup_eq_some lk,e₁,e₂,del,eq,put]
      exact .cons tail fresh.2
    have eq : Function.update (x.row w) 0 (.ptr j) = x.row (.ptr j) := by
      funext k;fin_cases k <;> simp [Span.row]
    have post : Link f (.ptr i) (put x (y::ys)) (s.heap.insert i (x.row (.ptr j))) := by
      rw [put,ite_eq_right test,heap,Finmap.insert_insert]
      exact .cons (.cons tail n) (by simp [fresh.1,fresh.2])
    by_cases r : x.right = .nil
    · have l : y.left ≠ .nil := fun h => test ⟨r,h⟩
      simp +decide [fold,Step.seqList,Step.exec,Store.put,cur,rd,top,nil,e,a,b,r,lk,l,eq]
      exact post
    simp +decide [fold,Step.seqList,Step.exec,Store.put,cur,rd,top,nil,e,a,r,eq]
    exact post

theorem fold_runs (cur : s.reg 32 = .ptr i) (nil : s.reg 33 = .nil)
    (heap : s.heap = h.insert i (x.row w)) (fresh : i ∉ h)
    (acc : Link f (s.reg 34) xs h) :
    ∃ t, (fold.toRoutine 33).Runs s t fold.cost s.size ∧ t.reg 32 = w ∧
      t.reg 33 = .nil ∧ Link f (t.reg 34) (put x xs) t.heap := by
  obtain ⟨t,go,head,z,_,rep⟩ := fold_keep cur nil heap fresh acc
  exact ⟨t,go,head,z,rep⟩

end Fusion

end DCH.Unified.Merger.SiteWorklist
