module

public import DCH.Unified.Merger.SymbolicBridgeSearch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PointerBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch
open PerturbCmp (activePool decidePred polyCmpX predClock)
open scoped Classical

abbrev Links := ℕ → Bool → Option ℕ

def linkWord (addr : ℕ → ℕ) : Option ℕ → Word
  | none => .nil
  | some i => .ptr (addr i)

/-- All three words are pointers or nil. The lower fence precedes the first
allowed vertex, whereas the upper fence is the first excluded vertex. -/
structure PtrWindow where
  loPtr : Word
  curPtr : Word
  hiPtr : Word

def PtrWindow.ofWindow (addr : ℕ → ℕ) (n : ℕ) (w : Window) : PtrWindow :=
  ⟨if w.lo = 0 then .nil else .ptr (addr (w.lo - 1)), .ptr (addr w.atIndex),
   if w.hi = n then .nil else .ptr (addr w.hi)⟩

def ptrRow (addr : ℕ → ℕ) (C : SymSearchChain) (jump : Links) (i : ℕ) : Fin 10 → Word :=
  let p := (C.node i).point
  ![.scalar p.pt.1, .scalar p.pt.2, .scalar (p.tag.code : ℝ),
    if i = 0 then .nil else .ptr (addr (i-1)),
    if i+1 = C.length then .nil else .ptr (addr (i+1)),
    linkWord addr (jump i false), linkWord addr (jump i true), .nil, .nil, .nil]

/-- Indices in this specification are proof data only. A directed shortcut
already clears the newly tightened fence. -/
structure Layout (addr : ℕ → ℕ) (C : SymSearchChain) (jump : Links) : Prop where
  injective : ∀ i < C.length, ∀ j < C.length, addr i = addr j → i = j
  prev_eq : ∀ i < C.length,
    (C.node i).prev = if i = 0 then none else some (C.node (i - 1)).point
  next_eq : ∀ i < C.length,
    (C.node i).next = if i + 1 = C.length then none else some (C.node (i + 1)).point
  directed : ∀ i < C.length, ∀ d j, jump i d = some j →
    j < C.length ∧ (if d then i < j else j < i)

structure PtrChainStored (h : HeapFrame.Rows 10) (addr : ℕ → ℕ)
    (C : SymSearchChain) (jump : Links) : Prop extends Layout addr C jump where
  nodeRow : ∀ i < C.length, h.lookup (addr i) = some (ptrRow addr C jump i)

variable {h : HeapFrame.Rows 10} {addr : ℕ → ℕ} {C : SymSearchChain} {jump : Links}

theorem PtrChainStored.pointRow (hc : PtrChainStored h addr C jump) {i : ℕ}
    (hi : i < C.length) : TaggedPointRow h (addr i) (C.node i).point :=
  ⟨_, hc.nodeRow i hi, rfl, rfl, rfl⟩

theorem PtrChainStored.neighborsRow (hc : PtrChainStored h addr C jump) {i : ℕ}
    (hi : i < C.length) : SearchNeighborsRow h (addr i) (C.node i) := by
  refine ⟨addr (i-1), addr (i+1), _, hc.nodeRow i hi, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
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

def OrderedX (C : SymSearchChain) : Prop :=
  ∀ i < C.length, ∀ j < C.length,
    decidePred polyCmpX ![(C.node i).point, (C.node j).point] = .lt ↔ i < j

theorem orderedX_of_matches {U S : Finset Point} {t : Params} {E : SearchChain S}
    (pool : C.pointsIn U) (hm : C.MatchesAt t E)
    (cmp : ∀ a ∈ activePool U, ∀ b ∈ activePool U,
      Perturb.HasSign (decidePred polyCmpX ![a,b]) ((a.eval t).1 - (b.eval t).1)) :
    OrderedX C := by
  intro i hi j hj
  have ord := E.ordered i (hm.length_eq.symm ▸ hi) j (hm.length_eq.symm ▸ hj)
  rw [hm.node_eq i hi, hm.node_eq j hj] at ord
  have hs := cmp _ (pool i hi (C.node i).point (by simp [SymNeighbors.points]))
    _ (pool j hj (C.node j).point (by simp [SymNeighbors.points]))
  rw [ord]
  change _ ↔ ((C.node i).point.eval t).1 < ((C.node j).point.eval t).1
  cases e : decidePred polyCmpX ![(C.node i).point,(C.node j).point] <;>
    rw [e] at hs <;> simp only [Perturb.HasSign] at hs <;> simp <;> linarith

end DCH.Unified.Merger.PointerBridgeSearch
end
