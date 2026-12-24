module

public import DCH.Hull.ChartEpochLive
import Mathlib.Tactic

/-! Wire the two roster routines to the chart bank. On return the
private registers contain the new heads and the updated live count.
Port six retains the newly allocated address or the erased locator. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster
open PointerMachine HeapFrame
open Merger.Physical.BridgeCode (Script Atom assign ops)
open scoped Classical

variable {K : ℕ} (H : Header K)

structure Distinct : Prop where
  live : H.live≠H.points
  chain : H.live≠H.arena
  heads : H.points≠H.arena
  level : H.level≠H.live ∧ H.level≠H.points ∧ H.level≠H.arena

def Held (s t : Memory K 6) : Prop :=
  ∀ i,i≠H.live → i≠H.points → i≠H.arena → t.extra i=s.extra i

def setup : Script (9+K) 6 := ops [.assignment (.copy (slot H.points) (port 0)),
  .assignment (.copy (slot H.arena) (port 3))]

theorem setup_runs (s : Memory K 6) :
    ∃ t,((setup H).code (port 0)).Runs s t 4 s.size ∧ t.heap=s.heap ∧ t.extra=s.extra ∧
      t.reg (port 0)=s.extra H.points ∧ t.reg (port 3)=s.extra H.arena ∧
      ∀ i : Fin 9,i≠0 → i≠3 → t.reg (port i)=s.reg (port i) := by
  let t := (s.put (port 0) (s.reg (slot H.points))).put (port 3) (s.reg (slot H.arena))
  have eval_ : (setup H).exec s=some t := by
    simp [setup,ops,Script.exec,Atom.exec,Assignment.eval,t,Store.put,
      Function.update_of_ne (slot_ne _ _)]
  refine ⟨t,((setup H).sound (port 0) eval_).1,rfl,?_,rfl,rfl,?_⟩
  · funext i
    change t.reg (slot i)=s.reg (slot i)
    simp [t,Store.put,Function.update_of_ne (slot_ne _ _)]
  · intro i ne no
    simp [t,Store.put,Function.update_of_ne (port_diff ne),Function.update_of_ne (port_diff no)]

def amount (erase : Bool) (n : ℕ) := if erase then n-1 else n+1

def save : Script (9+K) 6 := ops [
  .assignment (.copy (port 0) (slot H.points)),
  .assignment (.copy (port 3) (slot H.arena)),
  .assignment (.copy (slot H.live) (port 3)),
  .assignment (.clear (port 0))]

def bump (erase : Bool) : Script (9+K) 6 :=
  ops [.assignment (.constant 1 (port 0)),
    .assignment (.arithmetic (if erase then .sub else .add) (port 3) (port 0) (slot H.live))]

def finish (erase : Bool) : Routine (9+K) 6 :=
  .seq (port 0) ((save H).code (port 0)) (.seq (port 0) ((Header.normalize K).code (port 0))
    ((bump H erase).code (port 0)))

theorem different {i j : Fin K} (ne : i≠j) : slot i ≠ slot j := by simp [slot,ne]

theorem finish_runs (d : Distinct H) (s : Memory K 6) (erase : Bool) {n}
    (count : Header.Count (s.extra H.live) n) (positive : erase=true → 0<n) :
    ∃ t,(finish H erase).Runs s t 16 s.size ∧ t.heap=s.heap ∧ Held H s t ∧
      t.extra H.points=s.reg (port 0) ∧ t.extra H.arena=s.reg (port 3) ∧
      t.extra H.live=.scalar (amount erase n) ∧ t.reg (port 6)=s.reg (port 6) := by
  let t := (((s.put (slot H.points) (s.reg (port 0))).put (slot H.arena) (s.reg (port 3))).put
    (port 3) (s.extra H.live)).put (port 0) .nil
  have start : (save H).exec s=some t := by
    change (save H).exec s=some ((((s.put (slot H.points) (s.reg (port 0))).put
      (slot H.arena) (s.reg (port 3))).put (port 3) (s.reg (slot H.live))).put (port 0) .nil)
    simp [save,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,
      Function.update_of_ne (Ne.symm (slot_ne _ _)),Function.update_of_ne (different d.live),
      Function.update_of_ne (different d.chain)]
  let a := t.put (port 3) (.scalar n)
  have normalize : (Header.normalize K).exec t=some a := by
    have r : t.reg (port 3)=s.extra H.live := rfl
    have z : t.reg (port 0)=.nil := rfl
    rcases count with ⟨rfl,nil⟩|v
    · simp [Header.normalize,Script.exec,Comparison.target,r,z,nil,assign,Atom.exec,
        Assignment.eval,a]
    · have keep : a=t := by unfold a;rw [←v,←r];simp [Store.put]
      simp [Header.normalize,Script.exec,Comparison.target,r,z,v,keep]
  let u := (a.put (port 0) (.scalar 1)).put (slot H.live) (.scalar (amount erase n))
  have final_ : (bump H erase).exec a=some u := by
    have r : a.reg (port 3)=.scalar n := rfl
    cases erase
    · simp [bump,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,
        port_diff,r,amount,u]
    · have ge := positive rfl
      simp [bump,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,
        port_diff,r,amount,u,Nat.cast_sub ge]
  have go := Routine.seq_runs (port 0) ((save H).sound (port 0) start).1
    (Routine.seq_runs (port 0) ((Header.normalize K).sound (port 0) normalize).1
      ((bump H erase).sound (port 0) final_).1)
  refine ⟨u,go.mono le_rfl (max_le le_rfl (max_le le_rfl le_rfl)),rfl,?_,?_,?_,?_,?_⟩
  · intro i il ip ia
    change u.reg (slot i)=s.reg (slot i)
    simp [u,a,t,Store.put,Function.update_of_ne (slot_ne _ _),
      Function.update_of_ne (different il),Function.update_of_ne (different ip),
      Function.update_of_ne (different ia)]
  · change u.reg (slot H.points)=_
    simp [u,a,t,Store.put,Function.update_of_ne (slot_ne _ _),
      Function.update_of_ne (different (Ne.symm d.live)),Function.update_of_ne (different d.heads)]
  · change u.reg (slot H.arena)=_
    simp [u,a,t,Store.put,Function.update_of_ne (slot_ne _ _),
      Function.update_of_ne (different (Ne.symm d.chain))]
  · change u.reg (slot H.live)=_
    simp [u,Store.put]
  · simp [u,a,t,Store.put,Function.update_of_ne (Ne.symm (slot_ne _ _)),port_diff]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster
