module

public import DCH.Unified.Merger.PhysMergerImpl.Cut
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Link
open PointerBridgeSearch
open SymbolicBridgeSearch (SymSearchChain)


def segment (A : SymSearchChain) (lo n : ℕ) : SymSearchChain :=
  ⟨n,fun i => ⟨if i = 0 then none else some (A.node (lo+(i-1))).point,
    (A.node (lo+i)).point,if i+1 = n then none else some (A.node (lo+(i+1))).point⟩⟩

def jumps (j : Links) (lo : ℕ) : Links :=
  fun i d => (j (lo+i) d).map (· - lo)

def Internal (j : Links) (lo n : ℕ) :=
  ∀ i < n, ∀ d y, j (lo+i) d = some y → lo ≤ y ∧ y < lo+n

variable {h : Rows 10} {a : ℕ → ℕ} {A : SymSearchChain} {j : Links} {lo n : ℕ}

theorem segment_stored (hc : PtrChainStored h a A j) (pos : 0 < n)
    (bound : lo+n ≤ A.length) (internal : Internal j lo n) :
    PtrChainStored (cut h (a lo) (a (lo+(n-1)))) (fun i => a (lo+i))
      (segment A lo n) (jumps j lo) := by
  have inj {i k : ℕ} (hi : i < n) (hk : k < n) : a (lo+i) = a (lo+k) ↔ i = k :=
    ⟨fun e => Nat.add_left_cancel (hc.injective _ (by omega) _ (by omega) e),fun e => by rw [e]⟩
  refine ⟨⟨fun _ hi _ hk => (inj hi hk).mp,fun _ _ => rfl,fun _ _ => rfl,?_⟩,?_⟩
  · intro i hi d y e
    change i < n at hi
    obtain ⟨z,link,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨lower,upper⟩ := internal i hi d z link
    have direction := (hc.directed _ (by omega) d z link).2
    change z-lo < n ∧ _
    cases d <;> simp only [Bool.false_eq_true,↓reduceIte] at direction ⊢ <;> omega
  intro i hi
  change i < n at hi
  have back : a (lo+i) = a lo ↔ i = 0 := inj hi pos
  have ahead := inj hi (show n-1 < n by omega)
  have old := hc.nodeRow (lo+i) (by omega)
  have link (d) : linkWord (fun i => a (lo+i)) (jumps j lo i d) = linkWord a (j (lo+i) d) := by
    unfold jumps
    cases e : j (lo+i) d with
    | none => rfl
    | some y =>
      change Word.ptr (a (lo+(y-lo))) = .ptr (a y)
      rw [Nat.add_sub_of_le (internal i hi d y e).1]
  unfold cut
  rw [get_put (get_put old _ _ _) _ _ _]
  simp only [back,ahead]
  congr 1
  funext f
  by_cases first : i = 0
  · subst i
    by_cases last : 0 = n-1
    · simp only [ite_eq_left last,↓reduceIte]
      fin_cases f <;> simp +decide [ptrRow,segment,link,show n = 1 by omega]
    simp only [ite_eq_right last,↓reduceIte]
    have ne : lo+1 ≠ A.length := by omega
    have ne' : 1 ≠ n := by omega
    fin_cases f <;> simp +decide [ptrRow,segment,link,ne,ne']
  have sub : lo+i-1 = lo+(i-1) := by omega
  by_cases last : i = n-1
  · simp only [ite_eq_left last,ite_eq_right first]
    have eq : i+1 = n := by omega
    fin_cases f <;> simp +decide [ptrRow,segment,link,eq,first,sub]
  simp only [ite_eq_right last,ite_eq_right first]
  have ne : lo+(i+1) ≠ A.length := by omega
  have ne' : i+1 ≠ n := by omega
  fin_cases f <;> simp +decide [ptrRow,segment,link,first,sub,ne,ne',Nat.add_assoc]

end Link

end DCH.Unified.Merger.PhysMergerImpl
