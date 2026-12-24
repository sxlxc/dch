module
public import DCH.Unified.Merger.DisjointCoreCreate.TreeTargets
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open FingerTree24Mut (Item Tree24Model)
open FingerTree24 (parentField)
open Splitter (firstPtr lastPtr values)
open SplitterFast
namespace Payload

def LocalRow (h : Heap) (r : Row) := ∀ f j, r f = .ptr j → j ∈ h.keys

structure Sealed (w : Word) (es : List (ℝ × Word)) (p : ℕ) (h : Heap) : Prop where
  closed : fastSplitter.closed w es (CertRefine.SplitterIO.allBoth _) p h
  head : ∀ j, w = .ptr j → j ∈ h.keys
  flag : ∀ i r, h.lookup i = some r → r 9 = .scalar 0 → w = .ptr i → r 8 = .nil
  reach : Targets h es
  firm : ∀ i r, w = .ptr i → h.lookup i = some r → r 9 = .scalar 2 → r 0 ≠ .nil ∧ r 4 ≠ .nil

variable {a h : Heap} {xs : List Item} {root p i j : ℕ} {w : Word} {v : Fin 32 → Word}

theorem header (tree : Tree24Model root xs p a) (rt : v 0 = .ptr root)
    (left : v 24 = .ptr i) (right : v 25 = .ptr j)
    {r q : Row} (lk : a.lookup i = some r) (rd : a.lookup j = some q)
    (six : v 6 = .scalar 0) (l : v 7 = r parentField) (u : v 8 = q parentField)
    (b : v 9 = .nil) (c : v 10 = .nil) (d : v 11 = .nil) : LocalRow a (snap v false) := by
  have top : root ∈ a.keys := by
    obtain ⟨_,t,e,_,_,_,keys,_⟩ := tree
    rw [keys,← e];exact List.mem_toFinset.mpr (FingerTree24SplitJoin.root_mem t)
  intro f k e
  fin_cases f <;> simp +decide [snap,rt,left,right,six,l,u,b,c,d] at e
  · exact e ▸ top
  · exact e ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  · exact e ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  · exact tree.closed_ptrs _ _ lk parentField (by decide) k e
  exact tree.closed_ptrs _ _ rd parentField (by decide) k e

theorem packed {q : ℕ} (tree : Tree24Model root xs p a)
    (one : Single v (values xs) (CertRefine.SplitterIO.allBoth _) q a)
    (hdr : Header false w v a h) (safe : LocalRow a (snap v false)) :
    Sealed w (values xs) q h := by
  have closed : fastSplitter.closed w (values xs) (CertRefine.SplitterIO.allBoth _) q h :=
    .inr ⟨by simp [values,tree.nonempty],false,_,_,hdr,one⟩
  obtain ⟨z,rfl,_,rfl⟩ := hdr
  have firm : ∀ i r, Word.ptr z = .ptr i → (a.insert z (snap v false)).lookup i = some r →
      r 9 = .scalar 2 → r 0 ≠ .nil ∧ r 4 ≠ .nil := by
    intro i r eq lk tag
    cases eq
    rw [Finmap.lookup_insert] at lk
    obtain rfl := Option.some.inj lk
    norm_num [snap,Splitter.Full.number] at tag
  refine ⟨closed,?_,?_,?_,firm⟩
  · intro j eq;cases eq;simp [keys_insert_eq]
  · intro i r lk e eq
    cases eq
    rw [Finmap.lookup_insert] at lk
    obtain rfl := Option.some.inj lk
    norm_num [snap,Splitter.Full.number] at e
  intro i r lk f j ptr
  have inc : j ∈ a.keys → j ∈ (a.insert z (snap v false)).keys := by
    rw [keys_insert_eq];exact Finset.mem_insert_of_mem
  by_cases e : i = z
  · subst i
    rw [Finmap.lookup_insert] at lk
    obtain rfl := Option.some.inj lk
    exact .inl (inc (safe f j ptr))
  rw [Finmap.lookup_insert_of_ne _ e] at lk
  exact (targets tree i r lk f j ptr).imp inc id

end Payload
end DCH.Unified.Merger.DisjointCoreCreate
