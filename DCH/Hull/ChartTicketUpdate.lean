module

public import DCH.Hull.ChartTicketInsert
public import DCH.Hull.ChartTicketRemove
import Mathlib.Tactic

/-! Common entry and exit conditions for the point registry in both
tagged rounds. Each call preserves the representation for its successor. -/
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

namespace Wiring
variable (W : Wiring K)

theorem add_runs (s : Memory K 6) (union : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (ok : W.Rep a ⟨s.extra,h⟩) (p : Point) (big room fresh) (arg : Argument s p) :
    ∃ t k, W.add.Runs s t (rate*(j+1)) (s.size+3) ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      W.Rep (a.add p big room fresh).ret ⟨t.extra,k⟩ ∧ W.Preserved s t ∧
      ∃i,t.reg (port 6)=.ptr i ∧ ∃r,k.lookup i=some r ∧ r 0=.scalar p.1 ∧ r 1=.scalar p.2 := by
  obtain ⟨_,_,_,stored⟩ := ok
  obtain ⟨t,k,run,heap,away,post,held,_,point⟩ :=
    W.add_detail s union dis stored p big room fresh arg
  exact ⟨t,k,run,heap,away,post,held,point⟩

theorem erase_runs (s : Memory K 6) (union : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (ok : W.Rep a ⟨s.extra,h⟩) (p : Point) (big live) (arg : Argument s p) :
    ∃ t k, W.erase.Runs s t (rate*(j+1)) (s.size+3) ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      W.Rep (a.erase p big live).ret ⟨t.extra,k⟩ ∧ W.Preserved s t ∧
      ∃i,t.reg (port 6)=.ptr i ∧ ∃r,k.lookup i=some r ∧ r 0=.scalar p.1 ∧ r 1=.scalar p.2 := by
  obtain ⟨_,_,_,stored⟩ := ok
  obtain ⟨t,k,run,heap,away,post,held,_,_,point⟩ :=
    W.erase_detail s union dis stored p big live arg
  exact ⟨t,k,run.mono le_rfl (Nat.le_add_right ..),heap,away,post,held,point⟩

end Wiring

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
