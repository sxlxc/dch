module

public import DCH.Unified.Merger.PointerBridgeSearch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState.SearchProof
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch
open PerturbCmp (activePool decidePred polyCmpX predClock)
open scoped Classical
open PointerBridgeSearch
open DCH.Unified.JoinDelete CertRefine MergerInit.Machine

/-- All fields inspected by the search machine. Field seven can carry a locator. -/
structure Readable (h : HeapFrame.Rows 10) (addr : ℕ → ℕ)
    (C : SymSearchChain) (jump : Links) : Prop extends Layout addr C jump where
  row : ∀ i < C.length, ∃ w, h.lookup (addr i) = some (Function.update (ptrRow addr C jump i) 7 w)

variable {h : HeapFrame.Rows 10} {addr : ℕ → ℕ} {C : SymSearchChain} {jump : Links}

theorem Readable.read (hc : Readable h addr C jump) {i : ℕ} (hi : i < C.length)
    (f : Fin 10) (ne : f ≠ 7) {s : Mem} (heap : s.heap = h)
    (p : R) (ptr : s.reg p = .ptr (addr i)) :
    (rRead p f 14).Runs s (s.put 14 (ptrRow addr C jump i f)) 1 s.size := by
  obtain ⟨w,lk⟩ := hc.row i hi
  have rd := rRead_runs s p f 14 ptr (heap.symm ▸ lk)
  rw [Function.update_of_ne ne] at rd
  exact rd

theorem Readable.pointRow (hc : Readable h addr C jump) {i : ℕ}
    (hi : i < C.length) : TaggedPointRow h (addr i) (C.node i).point := by
  obtain ⟨_,lk⟩ := hc.row i hi
  exact ⟨_,lk,rfl,rfl,rfl⟩

theorem Readable.neighborsRow (hc : Readable h addr C jump) {i : ℕ}
    (hi : i < C.length) : SearchNeighborsRow h (addr i) (C.node i) := by
  obtain ⟨_,lk⟩ := hc.row i hi
  refine ⟨addr (i-1), addr (i+1), _, lk, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hc.prev_eq i hi]
    change (if i = 0 then Word.nil else .ptr (addr (i-1))) = _
    split_ifs <;> rfl
  · rw [hc.next_eq i hi]
    change (if i+1 = C.length then Word.nil else .ptr (addr (i+1))) = _
    split_ifs <;> rfl
  · rw [hc.prev_eq i hi]
    split_ifs
    · trivial
    · exact hc.pointRow (by omega)
  · rw [hc.next_eq i hi]
    split_ifs
    · trivial
    · exact hc.pointRow (by omega)

end DCH.Unified.Merger.PosState.SearchProof
