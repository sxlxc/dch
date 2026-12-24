module

public import DCH.Hull.ChartTicketTransfer
import Mathlib.Tactic

/-! Fetch the owner of a live coordinate. Both the roster splice and
its caller receive the same address without a second search. -/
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
variable (W : Wiring K)

theorem entry_held {s t : Memory K 6} (ok : W.Entry a v addr d a.book ⟨s.extra,h⟩ scope)
    (rep_ : TicketTree.Local h (TicketTree.core (W.view t)) d a.book)
    (same : ∀i,W.Outside i → t.extra i=s.extra i) :
    W.Entry a v addr d a.book ⟨t.extra,h⟩ scope := by
  have old := ok.mounted
  refine ⟨⟨?_,?_,old.roster,old.release,old.unique,old.cover,?_,?_⟩,ok.indexed,?_⟩
  · change Header.Level (t.extra W.header.level) _
    rw [same _ W.level];exact old.level
  · change Header.Count (t.extra W.header.live) _
    rw [same _ W.live];exact old.count
  · exact (same _ W.points).trans old.first
  · exact (same _ W.arena).trans old.chain
  · exact rep_.transfer ok.indexed.index rfl rfl rfl

theorem lookup_runs (s : Memory K 6) (union : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (ok : W.Entry a v addr d a.book ⟨s.extra,h⟩ scope) (p : Point) (mem : p∈a.data.live)
    (arg : Argument s p) :
    let i := addr (TicketTree.target a p mem).val.1
    ∃ t,W.lookup.Runs s t (11+TicketTree.issueRate*(j+1)) s.size ∧ t.heap=s.heap ∧
      W.Entry a v addr d a.book ⟨t.extra,h⟩ scope ∧ (∀j,W.Outside j → t.extra j=s.extra j) ∧
      t.reg (port 6)=.ptr i ∧ (W.view t).reg 18=.ptr i ∧
      ∃l∈d.ids,d.coord l=p ∧ t.extra (W.bank 5)=.ptr l := by
  obtain ⟨x,y,_⟩ := W.prepared s
  let q := W.view (W.arranged s)
  obtain ⟨u,run,heap,rep_,ptr,l,mem_,coord,at_⟩ := TicketTree.before_erase a p mem (TicketTree.core q)
    union dis (W.entered ok) ok.indexed.unique ok.indexed.matches_ (x.trans arg.1) (y.trans arg.2)
  have call := TicketTree.owner.bank_runs (Store.extra (K:=1) q) run
  unfold TicketTree.core at call
  rw [Store.extend_base] at call
  obtain ⟨t,launch_,eq,route,kept⟩ := W.launch_runs s call le_rfl
  have view : TicketTree.core (W.view t)=u := by rw [route,TicketTree.core,Store.base_extend]
  rw [←view] at rep_ ptr at_
  have ready := W.entry_held ok rep_ kept.external
  have same : t.heap=s.heap := eq.trans heap
  have size : t.size=s.size := by simp [Store.size,same]
  have end_ : W.Entry a v addr d a.book ⟨(W.withPoint t).extra,h⟩ scope := by rw [W.point_extra];exact ready
  refine ⟨W.withPoint t,(Routine.seq_runs _ launch_ (W.point_runs t)).mono (by omega)
    (max_le le_rfl size.le),same,end_,W.after_point kept,?_,?_,l,mem_,coord,?_⟩
  · change (W.view t).reg 18=_;exact ptr
  · change (W.withPoint t).reg (W.route 18)=_
    simp only [withPoint,Store.put,Function.update_of_ne (W.free _ _).symm]
    exact ptr

  · rw [W.point_extra];exact at_

end Wiring

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
