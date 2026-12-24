module

public import DCH.Unified.Merger.PhysMergerImpl.Rows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Bypass
open MergerReplace.Search (atAddr node model front back first_eq last_eq bypass)
open PointerBridgeSearch


variable {h g : Rows 10} {xs : List TaggedPoint} {ads : List ℕ}

theorem Chain.onHeap (a : Chain h xs ads) (inc : Seed.Contains h g) :
    ∃ jump, PtrChainStored g (atAddr ads) (model xs) jump := by
  obtain ⟨j,stored⟩ := a.stored
  exact ⟨j,stored.toLayout,fun i hi => inc _ _ (stored.nodeRow i hi)⟩

theorem Chain.safe (a : Chain h xs ads) : Pointers h h.keys := by
  intro i r lk f j ptr
  have m : i ∈ h.keys := Finmap.mem_of_lookup_eq_some lk
  rw [a.keys,List.mem_toFinset] at m
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨jump,stored⟩ := a.stored
  have lt : k < (model xs).length := by change k < xs.length; rw [← a.len]; exact hk
  have rd := stored.nodeRow k lt
  rw [show atAddr ads k = ads[k] by simp [atAddr,hk]] at rd
  obtain rfl := Option.some.inj (lk.symm.trans rd)
  have mem (n) (hn : n < (model xs).length) : atAddr ads n ∈ h.keys :=
    Finmap.mem_of_lookup_eq_some (stored.nodeRow n hn)
  have target (d) (p : linkWord (atAddr ads) (jump k d) = .ptr j) : j ∈ h.keys := by
    cases eq : jump k d with
    | none => simp [eq,linkWord] at p
    | some n =>
      rw [eq,linkWord] at p
      obtain rfl := Word.ptr.inj p
      exact mem n (stored.directed _ lt _ _ eq).1
  fin_cases f <;> simp +decide [ptrRow] at ptr
  · split at ptr
    · contradiction
    obtain rfl := Word.ptr.inj ptr
    exact mem _ (by omega)
  · split at ptr
    · contradiction
    obtain rfl := Word.ptr.inj ptr
    exact mem _ (by omega)
  · exact target false ptr
  exact target true ptr

end Bypass

end DCH.Unified.Merger.PhysMergerImpl
