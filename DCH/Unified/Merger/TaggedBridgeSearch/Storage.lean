module

public import DCH.Unified.Merger.PointerBridgeSearch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TaggedBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch PointerBridgeSearch
open HeapFrame DCH.Unified.JoinDelete
open scoped Classical

/-- The symbolic model and its current directed bypass map. -/
structure SymChain where
  model : SymSearchChain
  jump : Links

abbrev SymChain.length (A : SymChain) := A.model.length

def taggedRow (addr : ℕ → ℕ) (tag : ℕ → Word) (A : SymChain) (i : ℕ) :=
  Function.update (ptrRow addr A.model A.jump i) 7 (tag i)

structure PtrChainTagged (h : Rows 10) (addr : ℕ → ℕ) (tag : ℕ → Word)
    (A : SymChain) : Prop extends Layout addr A.model A.jump where
  nodeRow : ∀ i < A.length, h.lookup (addr i) = some (taggedRow addr tag A i)

def chainKeys (addr : ℕ → ℕ) (n : ℕ) := (Finset.range n).image addr

/-- Proof projection only. Apply a single-word mask precisely on the chain. -/
def eraseField7 (h : Rows 10) (addr : ℕ → ℕ) (n : ℕ) :=
  Patch.install addr (fun _ f => if f = 7 then some .nil else none) h (List.range n)

variable {h : Rows 10} {addr : ℕ → ℕ} {tag : ℕ → Word} {A : SymChain}

theorem eraseField7_frame {x n : ℕ} (hx : x ∉ chainKeys addr n) :
    (eraseField7 h addr n).lookup x = h.lookup x :=
  Patch.install_frame _ _ _ fun i hi e => hx
    (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (List.mem_range.mp hi),e.symm⟩)

theorem PtrChainTagged.erase7 (hc : PtrChainTagged h addr tag A) :
    PtrChainStored (eraseField7 h addr A.length) addr A.model A.jump := by
  refine ⟨hc.toLayout,?_⟩
  intro i hi
  unfold eraseField7
  rw [Patch.install_lookup hc.toLayout _ _ (fun _ m => List.mem_range.mp m)
    (List.mem_range.mpr hi),hc.nodeRow i hi]
  congr 1
  funext f
  by_cases eq : f = 7
  · subst f; rfl
  simp [Patch.applyEdit,taggedRow,eq]

theorem PtrChainTagged.pointRow (hc : PtrChainTagged h addr tag A) {i : ℕ}
    (hi : i < A.length) : TaggedPointRow h (addr i) (A.model.node i).point :=
  ⟨_, hc.nodeRow i hi, rfl, rfl, rfl⟩

theorem PtrChainTagged.neighborsRow (hc : PtrChainTagged h addr tag A) {i : ℕ}
    (hi : i < A.length) : SearchNeighborsRow h (addr i) (A.model.node i) := by
  refine ⟨addr (i-1), addr (i+1), _, hc.nodeRow i hi, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [hc.prev_eq i hi]
    change (if i = 0 then Word.nil else .ptr (addr (i-1))) = _
    split_ifs <;> rfl
  · rw [hc.next_eq i hi]
    change (if i+1 = A.length then Word.nil else .ptr (addr (i+1))) = _
    split_ifs <;> rfl
  · rw [hc.prev_eq i hi]
    split_ifs
    · trivial
    · exact hc.pointRow (by omega)
  · rw [hc.next_eq i hi]
    split_ifs
    · trivial
    · exact hc.pointRow (by unfold SymChain.length at *; omega)

theorem PtrChainTagged.closed_ptrs (hc : PtrChainTagged h addr tag A)
    {allowed : Finset ℕ} (ok : ∀ i < A.length, tag i = .nil ∨ ∃ j ∈ allowed, tag i = .ptr j)
    {i : ℕ} (hi : i < A.length) {row} (rd : h.lookup (addr i) = some row)
    (f : Fin 10) (j : ℕ) (ptr : row f = .ptr j) :
    j ∈ chainKeys addr A.length ∪ allowed := by
  obtain rfl := Option.some.inj (rd.symm.trans (hc.nodeRow i hi))
  have mem (n) (hn : n < A.length) : addr n ∈ chainKeys addr A.length ∪ allowed :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr hn,rfl⟩)
  have target (d) (p : linkWord addr (A.jump i d) = .ptr j) :
      j ∈ chainKeys addr A.length ∪ allowed := by
    cases eq : A.jump i d with
    | none => simp [eq,linkWord] at p
    | some n =>
      rw [eq,linkWord] at p
      obtain rfl := Word.ptr.inj p
      exact mem n (hc.directed _ hi _ _ eq).1
  fin_cases f <;> simp +decide [taggedRow,ptrRow] at ptr
  · split at ptr
    · contradiction
    obtain rfl := Word.ptr.inj ptr
    exact mem _ (by omega)
  · split at ptr
    · contradiction
    obtain rfl := Word.ptr.inj ptr
    exact mem _ (by unfold SymChain.length at *; omega)
  · exact target false ptr
  · exact target true ptr
  rcases ok i hi with nil|⟨k,hk,e⟩
  · simp [nil] at ptr
  rw [e] at ptr
  exact Finset.mem_union_right _ ((Word.ptr.inj ptr) ▸ hk)

end DCH.Unified.Merger.TaggedBridgeSearch
