module

public import DCH.Unified.Bootstrap.Functor.Scan
import Mathlib.Tactic

/-! Protect the two scan cursors, node, level, boundary and attached
header from the old-epoch sweep and the new-epoch initializer. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


open Merger.Physical.BridgeCode (Script Atom ops)
open Reload (cursor)

abbrev Wide (J : PhysJoinDelete M) (S : PhysSecondary hp X) := PointerMachine.Store (Regs J S + 8) 12
abbrev WideCode (J : PhysJoinDelete M) (S : PhysSecondary hp X) := Routine (Regs J S + 8) 12

def snapshot (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Script (Regs J S + 8) 12 :=
  ops [.assignment (.copy (Fin.castAdd 8 (scanMap J S 1)) (cursor _ 0)),
    .assignment (.copy (Fin.castAdd 8 (scanMap J S 1)) (cursor _ 1)),
    .assignment (.clear (cursor _ 2)),
    .assignment (.copy (Fin.castAdd 8 (low J S (rNode 2))) (cursor _ 3)),
    .assignment (.copy (Fin.castAdd 8 (saved J S 11)) (cursor _ 4)),
    .assignment (.copy (Fin.castAdd 8 (saved J S 12)) (cursor _ 5)),
    .assignment (.copy (Fin.castAdd 8 (header J S)) (cursor _ 6))]

def restoreInputs (J : PhysJoinDelete M) (S : PhysSecondary hp X) : Script (Regs J S + 8) 12 :=
  ops [.assignment (.copy (cursor _ 4) (Fin.castAdd 8 (saved J S 11))),
    .assignment (.copy (cursor _ 5) (Fin.castAdd 8 (saved J S 12))),
    .assignment (.copy (cursor _ 6) (Fin.castAdd 8 (header J S)))]

@[simp] theorem cursor_low {R : ℕ} (i : Fin 8) (k : Fin R) : cursor R i ≠ Fin.castAdd 8 k := by
  intro eq; have := congrArg Fin.val eq; simp [cursor] at this; omega

@[simp] theorem low_cursor {R : ℕ} (k : Fin R) (i : Fin 8) : Fin.castAdd 8 k ≠ cursor R i :=
  Ne.symm (cursor_low i k)

@[simp] theorem cursor_eq {R : ℕ} (i k : Fin 8) : cursor R i = cursor R k ↔ i = k := by
  simp [cursor, Fin.ext_iff]

@[simp] theorem extended_cursor {R : ℕ} (s : PointerMachine.Store R 12) (e : Fin 8 → Word) (k) :
    (s.extend e).reg (cursor R k) = e k := by simp [cursor, Store.extend]

variable {r a : ℕ}

structure Saved (e : Fin 8 → Word) (head : Word) (r a j : ℕ) : Prop where
  ptr : e 0 = head
  first : e 1 = head
  zero : e 2 = .nil
  node : e 3 = .ptr r
  level : e 4 = .scalar j
  edge : e 5 = .scalar ((2^(j+1) : ℕ) : ℝ)
  hdr : e 6 = .ptr a

set_option maxHeartbeats 450000 in
theorem snapshot_runs (s : Mem J S) (e : Fin 8 → Word)
    (node : s.reg (low J S (rNode 2)) = .ptr r) (hdr : s.reg (header J S) = .ptr a)
    (level : s.reg (saved J S 11) = .scalar j)
    (limit : s.reg (saved J S 12) = .scalar ((2^(j+1) : ℕ) : ℝ)) :
    ∃ f, ((snapshot J S).code (cursor _ 7)).Runs (s.extend e) (s.extend f) 14 s.size ∧
      Saved f (s.reg (scanMap J S 1)) r a j := by
  let y := s.extend e
  let w := s.reg (scanMap J S 1)
  let t := (((((((y.put (cursor _ 0) w).put (cursor _ 1) w).put (cursor _ 2) .nil).put
    (cursor _ 3) (.ptr r)).put (cursor _ 4) (.scalar j)).put (cursor _ 5)
      (.scalar ((2^(j+1) : ℕ) : ℝ))).put (cursor _ 6) (.ptr a))
  change s.reg (Fin.castAdd (WorkRegs J S) (rNode 2)) = _ at node
  have ev : (snapshot J S).exec y = some t := by
    simp [snapshot, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, t, y, w,
      Store.extend, level, limit, hdr, node]
  have base : t.base (K := 8) = s := by
    have h : t.base (K := 8) = y.base (K := 8) := by
      simp [t, Store.base, Store.put]
    exact h.trans (Store.base_extend ..)
  refine ⟨t.extra, ?_, ?_⟩
  · have run := ((snapshot J S).sound (cursor _ 7) ev).1
    have eq : s.extend (t.extra (K := 8)) = t := by
      exact (congrArg (fun z : Mem J S => z.extend (t.extra (K := 8))) base.symm).trans (Store.extend_base t)
    rw [eq]; exact run
  · constructor <;> simp [Store.extra, t, Store.put, w, cursor, Fin.ext_iff]

set_option maxHeartbeats 450000 in
theorem restoreInputs_runs (s : Mem J S) {e : Fin 8 → Word} {w : Word} (info : Saved e w r a j) :
    ∃ v : Mem J S, ((restoreInputs J S).code (cursor _ 7)).Runs (s.extend e) (v.extend e) 6 s.size ∧
      v.heap = s.heap ∧ v.reg (header J S) = .ptr a ∧
      Counter.Given false (RegisterMap.gather (bankMap J S) v) (j+1) := by
  let v := ((s.put (saved J S 11) (e 4)).put (saved J S 12) (e 5)).put (header J S) (e 6)
  let t := (((s.extend e).put (Fin.castAdd 8 (saved J S 11)) (e 4)).put
    (Fin.castAdd 8 (saved J S 12)) (e 5)).put (Fin.castAdd 8 (header J S)) (e 6)
  have ev : (restoreInputs J S).exec (s.extend e) = some t := by
    simp [restoreInputs, ops, Script.exec, Atom.exec, Assignment.eval, t, Store.put, cursor, Store.extend]
  have base : t.base (K := 8) = v := by
    unfold Store.base v t
    simp only [Store.put, Store.extend, PointerMachine.Store.mk.injEq, and_true]
    funext k
    simp [Function.update_apply]
  have extra : t.extra (K := 8) = e := by
    funext k
    change t.reg (cursor _ k) = _
    simp [t, Store.put]
  have eq : t = v.extend e := (Store.extend_base t).symm.trans (by rw [base, extra])
  rw [eq] at ev
  refine ⟨v, ((restoreInputs J S).sound (cursor _ 7) ev).1, rfl, ?_, j, rfl, ?_, ?_⟩
  · simp [v, Store.put, info.hdr]
  · change v.reg (saved J S 11) = _
    simp [v, Store.put, saved, header, low, rBank, rHdr, Fin.ext_iff, info.level]
  · change v.reg (saved J S 12) = _
    simp [v, Store.put, saved, header, low, rBank, rHdr, Fin.ext_iff, info.edge]

end DCH.Unified.Bootstrap.Functor
