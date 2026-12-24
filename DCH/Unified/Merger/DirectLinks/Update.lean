module

public import DCH.Unified.Merger.DirectLinks.Account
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

structure Preserves (h g : Rows 10) (domain : Finset ℕ) : Prop where
  keys : g.keys = h.keys
  out : ∀ i, i ∉ domain → g.lookup i = h.lookup i
  low : ∀ i r, h.lookup i = some r → ∃ v, g.lookup i = some v ∧
    ∀ j : Fin 10, j.val < 2 → v j = r j

def Target (A : Finset ℕ) (w : Word) :=
  w = .nil ∨ ∃ i ∈ A, w = .ptr i

variable {h g k : Rows 10} {A : Finset ℕ} {s : State} {w p : Word}

theorem Preserves.refl (h : Rows 10) (A : Finset ℕ) : Preserves h h A :=
  ⟨rfl,fun _ _ => rfl,fun _ v l => ⟨v,l,fun _ _ => rfl⟩⟩

theorem Preserves.trans (a : Preserves h g A) (b : Preserves g k A) : Preserves h k A := by
  refine ⟨b.keys.trans a.keys,fun i m => (b.out i m).trans (a.out i m),?_⟩
  intro i r l
  obtain ⟨u,k,x⟩ := a.low _ _ l
  obtain ⟨v,n,y⟩ := b.low _ _ k
  exact ⟨v,n,fun j m => (y _ m).trans (x _ m)⟩

theorem overwrite {i : ℕ} {r v : Row} (mi : i ∈ A) (l : h.lookup i = some r)
    (e : ∀ j : Fin 10, j.val < 2 → v j = r j) : Preserves h (h.insert i v) A := by
  refine ⟨by rw [keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some l)],
    fun j m => Finmap.lookup_insert_of_ne _ (fun eq => m (eq ▸ mi)),?_⟩
  intro j u k
  by_cases eq : j = i
  · subst j
    obtain rfl := Option.some.inj (l.symm.trans k)
    exact ⟨v,Finmap.lookup_insert _,e⟩
  exact ⟨u,(Finmap.lookup_insert_of_ne _ eq).trans k,fun _ _ => rfl⟩

def back (h : Rows 10) (w p : Word) : Rows 10 :=
  match w with
  | .ptr i => h.insert i (Function.update (fieldAt h i) 3 p)
  | _ => h

def patch (cur prev : Fin regs) : Step regs 10 := .ifEq cur 8 .skip (.write cur 3 prev)

theorem patch_runs {cur prev : Fin regs} (pos : s.reg cur = w) (nil : s.reg 8 = .nil)
    (m : Target A w) (sub : A ⊆ s.heap.keys) :
    ∃ t, ((patch cur prev).toRoutine 8).Runs s t 2 s.size ∧ t.reg = s.reg ∧
      t.heap = back s.heap w (s.reg prev) ∧ Preserves s.heap t.heap A := by
  rcases m with rfl|⟨i,mi,rfl⟩
  · have ev : (patch cur prev).exec s = some s := by simp [patch,Step.exec,pos,nil]
    exact ⟨s,(Step.sound _ _ ev).1,rfl,rfl,.refl ..⟩
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (sub mi))
  let t : State := ⟨s.reg,s.heap.insert i (Function.update r 3 (s.reg prev))⟩
  have ev : (patch cur prev).exec s = some t := by simp [patch,Step.exec,pos,nil,lk,t]
  refine ⟨t,(Step.sound _ _ ev).1,rfl,by simp [t,back,show fieldAt s.heap i = r from funext (at_read lk)],overwrite mi lk ?_⟩
  intro j hj
  exact Function.update_of_ne (by omega) ..

def rehome (r : Row) (prev node owner : Word) : Row :=
  Function.update (Function.update (Function.update (Function.update r 4 .nil) 3 prev) 5 node) 7 owner

def adopt : Step regs 10 := .seqList [
  .write 16 4 8,.write 16 3 30,.write 16 5 31,.write 16 7 32,.read 16 1 12]

theorem adopt_runs {i : ℕ} {r : Row} (pub : s.reg 16 = .ptr i) (nil : s.reg 8 = .nil)
    (mi : i ∈ A) (rd : s.heap.lookup i = some r) :
    ∃ t, (adopt.toRoutine 8).Runs s t 9 s.size ∧ t.reg = (s.put 12 (r 1)).reg ∧
      t.heap = s.heap.insert i (rehome r (s.reg 30) (s.reg 31) (s.reg 32)) ∧
      Preserves s.heap t.heap A := by
  let t : State := ⟨(s.put 12 (r 1)).reg,s.heap.insert i (rehome r (s.reg 30) (s.reg 31) (s.reg 32))⟩
  have ev : adopt.exec s = some t := by
    simp +decide [adopt,Step.exec,Step.seqList,pub,nil,rd,t,rehome,Store.put]
  refine ⟨t,(Step.sound _ _ ev).1,rfl,rfl,overwrite mi rd ?_⟩
  intro j hj
  fin_cases j <;> first | rfl | contradiction

end Repair

end DCH.Unified.Merger.DirectLinks
