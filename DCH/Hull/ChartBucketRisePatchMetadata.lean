module

public import DCH.Hull.ChartBucketRisePatchReturnPage
import Mathlib.Tactic

/-! Metadata preservation implies that both resident release chains and the temporary path chain remain immediately sweepable after publication. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys (Page Item Key)
open Sentinels.Symbolic.RecordKeys
local notation "ρ" => BTree.Addressed.DirectoryMachine.row
open Merger.Physical.BridgeCode (Script Atom ops assign)
open PageEditMachine (Kept Ref keyRow descRow)
open QueryPageMachine (separator endpoint midpoint)
open PageKeyMachine (KeyAt CutAt)
open scoped Classical

variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {l r : Page α} {h k : Rows 4} {i j d n hd a b x y z u v w : ℕ}


variable {h k : Rows 6} {A : Finset ℕ} {xs : List ℕ} {q : Fin 6 → Word}

theorem Mutation.trim (m : Mutation h k A) (xs : List ℕ) :
    Mutation (Arena.clearedRows h xs) (Arena.clearedRows k xs) A := by
  refine ⟨?_,?_,?_⟩
  · ext i
    simp only [Finmap.mem_keys,Finmap.mem_iff,Arena.clearedRows_lookup]
    by_cases hi : i∈xs
    · simp [hi]
    · rw [ite_eq_right hi,ite_eq_right hi]
      have key : i∈k.keys ↔ i∈h.keys := by rw [m.shape]
      simp only [Finmap.mem_keys,Finmap.mem_iff] at key
      exact key
  · funext i
    have eq := congrFun m.metadata i
    by_cases hi : i∈xs <;> simp [Arena.metadata,Arena.clearedRows_lookup,hi] at eq ⊢
    exact eq
  · intro i hi
    simp only [Arena.clearedRows_lookup,m.outside _ hi]

theorem Mutation.link (m : Mutation h k A) (read : h.lookup i=some q) :
    ∃r,k.lookup i=some r ∧ r 4=q 4 ∧ r 5=q 5 := by
  have mem : i∈k.keys := m.shape ▸ Finmap.mem_of_lookup_eq_some read
  obtain ⟨r,hit⟩ := Finmap.mem_iff.mp mem
  have eq := congrFun m.metadata i
  simp only [Arena.metadata,read,hit,Option.map_some,Option.getD_some] at eq
  exact ⟨r,hit,congrFun eq 0,congrFun eq 1⟩

theorem Mutation.managed (m : Mutation h k A) (old : Arena.Managed (F:=4) h xs) :
    Arena.Managed (F:=4) k xs :=
  ⟨old.nodup,by rw [m.shape];exact old.live,by rw [m.metadata];exact old.thread⟩

theorem Mutation.owned (m : Mutation h k A) (old : NavigationRetirement.Owned h i xs) :
    NavigationRetirement.Owned k i xs := by
  obtain ⟨q,read,last⟩ := old.head
  obtain ⟨r,hit,_,same⟩ := m.link read
  exact ⟨m.managed old.managed,r,hit,same.trans last⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
