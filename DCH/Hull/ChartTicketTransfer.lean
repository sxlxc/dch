module

public import DCH.Hull.ChartTicketState
import Mathlib.Tactic

/-! Register transfers at the directory and roster boundary. These
preserve the four header values except for the updated release head. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical

variable {scope : Option (Finset ℕ)}

variable {σ : Type} {opsM : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec opsM rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j K : ℕ} {a : Tagged hs hp j} {v : Roster.Image a} {h k frame : Rows 6}
  {d e : TicketTree.Directory} {p : Point} {addr : Address → ℕ}

namespace Wiring
variable (W : Wiring K) {s t : Memory K 6}

theorem entered (ok : W.Entry a v addr d a.book ⟨s.extra,h⟩ scope) :
    TicketTree.Local h (TicketTree.core (W.view (W.arranged s))) d a.book := by
  obtain ⟨_,_,_,_,rt,n,exp⟩ := W.prepared s
  exact ok.book.transfer ok.indexed.index rt n exp

theorem done_held (ok : W.Stable s t) : W.Held s (W.done t) := by
  intro i hi ne
  change (W.done t).reg (slot i)=_
  rw [←ok.external i hi]
  change _=t.reg (slot i)
  simp [done,Store.put,Function.update_of_ne (slot_ne i _),Function.update_of_ne (Roster.different ne)]

theorem done_argument (ok : W.Stable s t) (arg : Argument s p) : Argument (W.done t) p := by
  have left : s.reg (port 1)=.scalar p.1 := arg.1
  have right : s.reg (port 2)=.scalar p.2 := arg.2
  change (W.done t).reg (port 1)=_ ∧ (W.done t).reg (port 2)=_
  simp [done,Store.put,Function.update_of_ne (slot_ne _ _).symm,port_diff,ok.ports,left,right]

theorem done_chain (s : Memory K 6) :
    (W.done s).extra W.header.arena=(W.view s).reg 19 := by
  change (W.done s).reg (slot W.header.arena)=_
  simp [done,Store.put,Function.update_of_ne (slot_ne _ _)]


def withPoint (s : Memory K 6) :=
  s.put (port 6) ((W.view s).reg 18)

theorem point_runs (s : Memory K 6) : W.point.Runs s (W.withPoint s) 1 s.size := by
  have ev : (Atom.assignment (.copy (W.route 18) (port 6))).exec s=some (W.withPoint s) := rfl
  exact (Atom.sound ev).1

theorem point_extra (s : Memory K 6) : (W.withPoint s).extra=s.extra := by
  funext i
  exact Function.update_of_ne (slot_ne i 6) ..

theorem after_point (ok : W.Stable s t) :
    ∀i,W.Outside i → (W.withPoint t).extra i=s.extra i := by
  intro i hi;rw [W.point_extra];exact ok.external i hi

end Wiring

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
