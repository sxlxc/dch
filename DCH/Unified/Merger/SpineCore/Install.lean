module
public import DCH.Unified.Merger.SpineCore.ThreadHeap
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

def Allowed (g : Heap) (ps : List Patch) (i : ℕ) (j : Fin 10) :=
  6 ≤ j.val ∧ (∃ r, g.lookup i = some r ∧ r j = .nil) ∧
    ∃ p ∈ ps, p.addr = i ∧ (j = p.a ∨ j = p.b)

def Valid (g : Heap) (p : Option ℕ) := ∀ i, p = some i → i ∈ g.keys

variable {g h : Heap} {ps : List Patch} {i : ℕ} {j : Fin 10} {p q : Option ℕ}

theorem blank (g : Heap) (ps : List Patch) : Mask g g ps :=
  ⟨rfl,fun _ r lk => ⟨r,lk,fun _ => .inl rfl⟩⟩

theorem Allowed.mem (a : Allowed g ps i j) : i ∈ g.keys := by
  obtain ⟨_,⟨_,lk,_⟩,_⟩ := a
  exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)

theorem install (m : Mask g h ps) (permit : ∀ i, p = some i → Allowed g ps i j)
    (v : Valid g q) : Mask g (updField h p j (optPtr q)) ps := by
  refine ⟨(updField_keys ..).trans m.keys,?_⟩
  intro i old lk
  obtain ⟨row,rd,ok⟩ := m.rows _ _ lk
  by_cases e : p = some i
  · obtain ⟨lo,⟨_,base,empty⟩,patch⟩ := permit i e
    obtain rfl := Option.some.inj (base.symm.trans lk)
    rw [e]
    refine ⟨_,updField_lookup_self _ _ rd,fun k => ?_⟩
    by_cases eq : k = j
    · subst k
      rw [Function.update_self]
      cases q with
      | none => exact .inl empty.symm
      | some n => exact .inr ⟨lo,empty,⟨n,.inl (v _ rfl),rfl⟩,patch⟩
    rw [Function.update_of_ne eq]
    exact ok k
  exact ⟨_,(updField_lookup_ne _ _ e).trans rd,ok⟩

def Site (g : Heap) (ps : List Patch) (p : Option ℕ) :=
  ∀ i, p = some i → Allowed g ps i 7 ∧ Allowed g ps i 8

theorem Site.valid (a : Site g ps p) : Valid g p := fun _ e => (a _ e).1.mem

theorem join_mask (m : Mask g h ps) (before : Site g ps p) (now : Site g ps (some i)) :
    Mask g (joinAt h p i) ps :=
  install (install m (fun _ e => (before _ e).2) now.valid)
    (fun _ e => (now _ e).1) before.valid

theorem active {s : Mem} {f : Heap} (a : Mask g h ps) (sp : Split s.heap h f)
    (v : Valid g p) : ∀ i, p = some i → i ∈ s.heap.keys := by
  intro i e
  rw [sp.eq,Finmap.keys_union,a.keys]
  exact Finset.mem_union_left _ (v _ e)

theorem separate {f : Heap} {k : Heap} (sp : Split k h f) (m : Mask g h ps)
    (v : Valid g p) (j : Fin 10) (w : Word) :
    Split (updField k p j w) (updField h p j w) f :=
  sp.poke (fun i e => Finmap.mem_keys.mp (m.keys.symm ▸ v i e)) j w

end DCH.Unified.Merger.SpineCore.Init
