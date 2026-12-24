module

public import DCH.Hull.ChartTicketTransfer
import Mathlib.Tactic

/-! Issue the ticket and return its address at port four. The roster
and current owner table remain valid until the one-row prepend. -/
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

theorem issue_runs (s : Memory K 6) (union : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (ok : W.Entry a v addr d a.book ⟨s.extra,h⟩ scope) (p : Point) (arg : Argument s p) :
    ∃ t k e xs, W.issue.Runs s t (63+18*TicketTree.cost d) (s.size+2) ∧ t.heap=k ∪ frame ∧
      k.Disjoint frame ∧ W.Entry a (v.extend xs) addr e (a.book.intern p).ret ⟨t.extra,k⟩ scope ∧
      TicketTree.Extends h k d e ∧ W.Held s t ∧ Argument t p ∧
      ∃ i∈e.ids,t.reg (port 4)=.ptr i ∧ e.coord i=p := by
  obtain ⟨x,y,blank,head,_⟩ := W.prepared s
  have old := ok.mounted
  have pool : TicketTree.Pool h v.all_ ((W.view (W.arranged s)).reg 23) scope :=
    ⟨old.release,old.unique,old.cover,head.trans old.chain⟩
  obtain ⟨u,k,e,xs,run,eq,sep,ext_,model,chain,one,links,i,mem,ptr,coord⟩ :=
    TicketTree.augment_runs _ union dis (W.entered ok) blank pool (x.trans arg.1)
      (y.trans arg.2) ok.indexed.unique ok.indexed.matches_
  obtain ⟨t,go,heap,route,stable⟩ := W.launch_runs s run (Nat.le_add_right ..)
  have held := W.done_held stable
  have head' := (W.done_chain t).trans (congrArg (fun w : TicketTree.Wide => w.reg 19) route)
  have joined : TicketTree.Pool k xs ((W.done t).extra W.header.arena) scope := by rw [head'];exact chain
  obtain ⟨after,index⟩ := Roster.extend ok.indexed old ext_ joined
    (held _ W.points W.distinct.heads) (held _ W.level W.distinct.level.2.2)
    (held _ W.live W.distinct.chain) model.model one links
  have full := Routine.seq_runs (port 0) go (W.finish_runs t)
  rw [←route,←W.done_view] at model
  refine ⟨W.done t,k,e,xs,full.mono (by omega) (max_le le_rfl go.output_size),
    heap.trans eq,sep,⟨after,index,?_⟩,ext_,held,W.done_argument stable arg,i,mem,?_,coord⟩
  · exact model.transfer index.index rfl rfl rfl
  · change (W.view t).reg 18=_
    rw [route];exact ptr

end Wiring

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
