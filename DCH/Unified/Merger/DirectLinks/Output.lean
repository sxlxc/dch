module

public import DCH.Unified.Merger.DirectLinks.Adopt
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Repair

def deliver : Step regs 10 := .seqList [
  .copy 17 0,.copy 26 4,.copy 27 5,.copy 24 6,.copy 25 7,.copy 28 10,.copy 29 11,
  .ifEq 20 8 (.clear 13) (.const 1 13)]

structure Output (s t : State) (bs : List ℕ) (shared : Prop) : Prop where
  top : t.reg 9 = s.reg 9
  packet : t.reg 0 = s.reg 17
  prevNode : t.reg 21 = s.reg 21
  nextNode : t.reg 22 = s.reg 22
  patchHead : t.reg 2 = Search.front bs
  patchTail : t.reg 3 = Back.last .nil bs
  bypassPrev : t.reg 10 = s.reg 28
  bypassNext : t.reg 11 = s.reg 29
  splitterLeaf : t.reg 6 = s.reg 24
  ownerShortcut : t.reg 7 = s.reg 25
  hullPrev : t.reg 4 = s.reg 26
  hullNext : t.reg 5 = s.reg 27
  wasShared : t.reg 13 = if shared then .scalar 1 else .nil

variable {h g live f : Rows 10} {s u : State} {bs : List ℕ} {shared : Prop}
    {I J : Inputs} {d : Directory} {loc : LocatorTable}

theorem deliver_runs (hi : ∀ i : Fin regs, 16 ≤ i.val → i.val ≤ 32 → u.reg i = s.reg i) (top : u.reg 9 = s.reg 9)
    (head : u.reg 2 = Search.front bs) (tail : u.reg 3 = Back.last .nil bs)
    (nil : u.reg 8 = .nil) (flag : u.reg 20 = .nil ↔ ¬ shared) :
    ∃ t, (deliver.toRoutine 8).Runs u t 16 u.size ∧ t.heap = u.heap ∧ Output s t bs shared := by
  let t := (((((((u.put 0 (u.reg 17)).put 4 (u.reg 26)).put 5 (u.reg 27)).put 6
    (u.reg 24)).put 7 (u.reg 25)).put 10 (u.reg 28)).put 11 (u.reg 29)).put 13
    (if shared then .scalar 1 else .nil)
  have ev : deliver.exec u = some t := by
    by_cases e : shared <;>
      simp +decide [deliver,Step.seqList,Step.exec,Store.put,t,nil,flag,e]
  refine ⟨t,(Step.sound _ _ ev).1,rfl,⟨top,?_,?_,?_,head,tail,?_,?_,?_,?_,?_,?_,rfl⟩⟩
  all_goals exact hi _ (by decide) (by decide)

theorem Preserves.frame (p : Preserves h g live.keys) (heap : h = live ∪ f)
    (dis : live.Disjoint f) (stable : Stable d I J loc live) :
    ∃ a, g = a ∪ f ∧ a.Disjoint f ∧ a.keys = live.keys ∧ Stable d I J loc a := by
  have inc : Seed.Contains f g := fun i r l => by
    rw [p.out _ (fun m => dis _ (Finmap.mem_keys.mp m) (Finmap.mem_of_lookup_eq_some l)),heap]
    exact under dis l
  obtain ⟨a,eq,df⟩ := separate inc
  rw [rows_union_comm df] at eq
  have keys : a.keys = live.keys := by
    have e := p.keys
    rw [eq,heap] at e
    ext i
    have m := Finset.ext_iff.mp e i
    simp only [Finmap.mem_keys,Finmap.mem_union] at m ⊢
    by_cases k : i ∈ f
    · exact iff_of_false (df i k) (fun u => dis _ u k)
    simpa [k] using m
  refine ⟨a,eq,rows_disjoint_comm df,keys,?_⟩
  intro q m n
  obtain ⟨r,lk,b⟩ := stable q m n
  have mem := Finmap.mem_of_lookup_eq_some lk
  obtain ⟨v,read,low⟩ := p.low _ _ (heap ▸ (Finmap.lookup_union_left mem).trans lk)
  have hit : loc.locate q ∈ a := Finmap.mem_keys.mp (keys.symm ▸ Finmap.mem_keys.mpr mem)
  rw [eq,Finmap.lookup_union_left hit] at read
  exact ⟨v,read,(low _ (by decide)).trans b⟩

end Repair

end DCH.Unified.Merger.DirectLinks
