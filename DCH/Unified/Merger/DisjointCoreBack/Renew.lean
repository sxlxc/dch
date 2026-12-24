module
public import DCH.Unified.Merger.DisjointCoreBack.Slab
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open Slab

def renewShortcutsCoreRoutine := Banks.join (routine 6) (routine 7) (Fin.castAdd _ 8)
def renewArgs (l r : Plan) := (Banks.store l.args r.args ∅).reg
def renewalSize (p : Plan) := p.old.length + p.vs.length + p.w.size
def renewalRate := 160 + Renew.clock

structure Renewed (l r : Plan) (f g : Heap) : Prop where
  parts : ∃ u b, Result l 6 f u ∧ Ready r u b ∧ Result r 7 b g

variable {l r : Plan} {h f : Heap}

theorem renewShortcutsCoreRoutine_runs (left : Ready l h f)
    (right : ∀ u, Result l 6 f u → ∃ b, Ready r u b) :
    ∃ t, renewShortcutsCoreRoutine.Runs ⟨renewArgs l r,h⟩ t
      (l.cost+1+r.cost) (h.keys.card+l.space+r.space) ∧ Renewed l r f t.heap := by
  obtain ⟨u,first_,a⟩ := routine_runs 6 left
  obtain ⟨b,ready⟩ := right u.heap a
  obtain ⟨t,next_,out⟩ := routine_runs 7 ready
  have le : u.heap.keys.card ≤ h.keys.card+l.space := first_.output_size
  exact ⟨_,(Banks.runs (Fin.castAdd _ 8) first_ next_).mono le_rfl (by omega),⟨u.heap,b,a,ready,out⟩⟩

theorem renewalWork (l r : Plan) :
    l.cost+1+r.cost ≤ renewalRate*(2+renewalSize l+renewalSize r) := by
  have step (p : Plan) : p.cost+1 ≤ renewalRate*(1+renewalSize p) := by
    have cap := Nat.mul_le_mul_left Renew.clock
      (show p.w.size+1 ≤ 1+renewalSize p by unfold renewalSize;omega)
    rw [Plan.cost,clock,work,Nat.mul_comm _ Renew.clock,renewalRate,Nat.add_mul 160]
    unfold renewalSize at *
    omega
  have a := step l
  have b := step r
  rw [show 2+renewalSize l+renewalSize r = (1+renewalSize l)+(1+renewalSize r) by omega,Nat.mul_add]
  omega

end DCH.Unified.Merger.DisjointCoreBack
