module

public import DCH.Unified.Merger.CertRefine.TreeRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine.Seed
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step Item C_pot_ins)
open Splitter (OpenTreeRep extendCost)
open scoped Classical

abbrev State := Store 80 10
abbrev Code := Routine 80 10

def bank (side : Bool) : Fin 32 ↪ Fin 80 :=
  ⟨fun i => ⟨(if side then 48 else 16) + i.val, by split <;> omega⟩,
    fun _ _ eq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩

theorem outside {i : Fin 80} (low : i.val < 16) (side : Bool) (j : Fin 32) : bank side j ≠ i := by
  intro e
  have h := congrArg Fin.val e
  cases side <;> simp [bank] at h <;> omega

theorem between (i j : Fin 32) : bank true j ≠ bank false i := by
  intro e
  have h := congrArg Fin.val e
  simp [bank] at h; omega

def call (side : Bool) : Code :=
  .seq 8 (rCopy 9 (bank side 30)) (RegisterMap.program (openSideRoutine side) (bank side))

/-- The bank carries a complete open handle. A later allocation may extend
the enclosing heap without changing the bank or this tree. -/
def Block (s : State) (side : Bool) (owned : Rows 10) (ps : List Point)
    (p : ℕ) (g f : Rows 10) :=
  ∃ xs : List Item, OpenTreeRep ⟨s.reg ∘ bank side,g ∪ f⟩ xs p g f ∧ Payloads owned side ps xs

variable {s t : State} {side : Bool} {owned g f : Rows 10} {ps : List Point} {p : ℕ}

theorem Block.stable (a : Block s side owned ps p g f)
    (eq : ∀ j, t.reg (bank side j) = s.reg (bank side j)) : Block t side owned ps p g f := by
  unfold Block
  rw [show t.reg ∘ bank side = s.reg ∘ bank side from funext eq]
  exact a

theorem Block.space (a : Block s side owned ps p g f) : g.keys.card ≤ 2*ps.length := by
  obtain ⟨xs,rep,pay⟩ := a
  have len : xs.length = ps.length := List.Forall₂.length_eq pay
  exact len ▸ rep.card_le

theorem Block.disjoint (a : Block s side owned ps p g f) : g.Disjoint f := by
  obtain ⟨_,rep,_⟩ := a
  exact rep.disj

theorem Block.closed (a : Block s side owned ps p g f)
    {i : ℕ} {r : Row} (rd : g.lookup i = some r) (j : Fin 10) (b : ℕ) (ptr : r j = .ptr b) :
    b ∈ g.keys ∨ b ∈ owned.keys := by
  obtain ⟨_,rep,pay⟩ := a
  exact tree_closed rep.shape pay rd j b ptr

theorem call_runs {d : Directory} {I : Inputs} {loc : LocatorTable} {root : ℕ}
    (rep : CoreRep d root I loc owned) (legal : I.Legal)
    (s : State) (side : Bool) (inc : Contains owned s.heap) (dir : s.reg 9 = .ptr root) :
    ∃ t q g work, (call side).Runs s t work (s.size + 2*(I.side side).length + 1) ∧
      t.heap = g ∪ s.heap ∧ Block t side owned (I.side side) q g s.heap ∧
      work + C_pot_ins*q ≤ (extendCost+8)*(I.side side).length + 17 ∧
      ∀ i : Fin 80, (∀ j, bank side j ≠ i) → t.reg i = s.reg i := by
  let u := s.put (bank side 30) (s.reg 9)
  let v := RegisterMap.gather (bank side) u
  have ptr : v.reg 30 = .ptr root := by simp [v,RegisterMap.gather,u,Store.put,dir]
  obtain ⟨z,xs,q,h,w,run,a,pay,_,cost⟩ := openSideRoutine_runs rep legal v side inc ptr
  let t := RegisterMap.store (bank side) u.reg z
  have go := RegisterMap.runs _ (bank side) u.reg run
  unfold v at go
  rw [RegisterMap.store_gather] at go
  have size : (RegisterMap.gather (bank side) u).size = s.size := rfl
  refine ⟨t,q,h,1+1+w,(Routine.seq_runs 8 (rCopy_runs s 9 (bank side 30)) go).mono le_rfl
    (by omega),a.heap,⟨xs,?_,pay⟩,by omega,?_⟩
  · have eq : (⟨t.reg ∘ bank side,h ∪ s.heap⟩ : Splitter.Mem) = z := by
      have e := RegisterMap.gather_store (bank side) u.reg z
      change (⟨t.reg ∘ bank side,z.heap⟩ : Splitter.Mem) = z at e
      rwa [← show z.heap = h ∪ s.heap from a.heap]
    rw [eq];exact a
  intro i hi
  exact (RegisterMap.outside _ _ _ hi).trans
    (Function.update_of_ne (hi 30).symm _ _)

end DCH.Unified.Merger.CertRefine.Seed
