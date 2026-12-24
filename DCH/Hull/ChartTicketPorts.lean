module

public import DCH.Hull.ChartTicketRetire
public import DCH.Machine.RegisterMap
import Mathlib.Tactic

/-! Wire the two real coordinates and the arena head into the ticket
program without disturbing any other chart registers. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

variable {σ : Type} {opsM : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec opsM rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j K : ℕ} {a : Tagged hs hp j} {v : Roster.Image a} {h k frame : Rows 6}
  {d e : TicketTree.Directory} {p : Point} {addr : Address → ℕ}

structure Wiring (K : ℕ) where
  header : Header K
  distinct : Roster.Distinct header
  bank : Fin 24 ↪ Fin K
  level : ∀ i,bank i≠header.level
  live : ∀ i,bank i≠header.live
  points : ∀ i,bank i≠header.points
  arena : ∀ i,bank i≠header.arena

namespace Wiring
variable (W : Wiring K)

def route : Fin 24 ↪ Fin (9+K) where
  toFun i := slot (W.bank i)
  inj' := by
    intro i j eq
    apply W.bank.injective
    simpa [slot] using eq

abbrev view (s : Memory K 6) : TicketTree.Wide := RegisterMap.gather W.route s

def Outside (i : Fin K) := ∀j,W.bank j≠i

def Held (s t : Memory K 6) : Prop :=
  ∀i,W.Outside i → i≠W.header.arena → t.extra i=s.extra i

theorem diff {i j : Fin 24} (ne : i≠j) : W.route i≠W.route j := fun eq => ne (W.route.injective eq)

theorem off {i : Fin K} (ok : W.Outside i) (j : Fin 24) : slot i≠W.route j := by
  intro eq
  apply ok j
  simpa [route,slot] using eq.symm

def setup : Script (9+K) 6 := ops [
  .assignment (.copy (port 1) (W.route 6)),.assignment (.copy (port 2) (W.route 13)),
  .assignment (.clear (W.route 19)),.assignment (.copy (slot W.header.arena) (W.route 23))]

def arranged (s : Memory K 6) : Memory K 6 :=
  (((s.put (W.route 6) (s.reg (port 1))).put (W.route 13) (s.reg (port 2))).put
    (W.route 19) .nil).put (W.route 23) (s.extra W.header.arena)

theorem free (i : Fin 9) (j : Fin 24) : port i≠W.route j :=
  (slot_ne (W.bank j) i).symm

theorem setup_runs (s : Memory K 6) :
    (W.setup.code (port 0)).Runs s (W.arranged s) 8 s.size := by
  have eq : s.extra W.header.arena=s.reg (slot W.header.arena) := rfl
  have ev : W.setup.exec s=some (W.arranged s) := by
    simp [setup,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,arranged,
      Function.update_of_ne (W.free _ _),Function.update_of_ne (W.off W.arena _),eq]
  exact (W.setup.sound (port 0) ev).1

theorem unchanged (s : Memory K 6) (i : Fin (9+K)) (outside : ∀j,W.route j≠i) :
    (W.arranged s).reg i=s.reg i := by
  simp [arranged,Store.put,Function.update_of_ne (outside _).symm]

theorem prepared (s : Memory K 6) :
    let t := W.view (W.arranged s)
    t.reg 6=s.reg (port 1) ∧ t.reg 13=s.reg (port 2) ∧ t.reg 19=.nil ∧
      t.reg 23=s.extra W.header.arena ∧
      t.reg 0=(W.view s).reg 0 ∧ t.reg 16=(W.view s).reg 16 ∧ t.reg 17=(W.view s).reg 17 := by
  have diff' (i j : Fin 24) : W.route i=W.route j ↔ i=j := W.route.injective.eq_iff
  simp [view,RegisterMap.gather,arranged,Store.put,diff']

end Wiring

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
