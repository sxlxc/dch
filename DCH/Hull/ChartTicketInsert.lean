module

public import DCH.Hull.ChartTicketIssue
import Mathlib.Tactic

/-! The full registry insertion uses the real allocation address. The
three extra rows cover a ticket, its tree node, and the roster row. -/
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

theorem add_detail (s : Memory K 6) (union : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (ok : W.Entry a v addr d a.book ⟨s.extra,h⟩ scope) (p : Point) (big room fresh) (arg : Argument s p) :
    ∃ t k, W.add.Runs s t (rate*(j+1)) (s.size+3) ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      W.Rep (a.add p big room fresh).ret ⟨t.extra,k⟩ scope ∧ W.Preserved s t ∧
      (∀ i∈h.keys,i∉d.area → i∉v.live → k.lookup i=h.lookup i) ∧
      ∃i,t.reg (port 6)=.ptr i ∧ ∃r,k.lookup i=some r ∧ r 0=.scalar p.1 ∧ r 1=.scalar p.2 := by
  obtain ⟨m,g,e,xs,go,eq,sep,ready,ext_,held,arg',ticket,active,ptr,coord⟩ :=
    W.issue_runs s union dis ok p arg
  obtain ⟨⟨r,read⟩,miss⟩ := ready.indexed.locate active
  obtain ⟨t,k,z,run,heap,apart,bound⟩ := Roster.bound_insert_runs W.distinct m p big room fresh
    eq sep ready.mounted arg' ptr read miss
  have full := Routine.seq_runs (port 0) go run
  have index := ready.indexed.insert eq active coord read bound
  let idx := m.heap.keys.sup Nat.succ
  have live : idx∈z.live := by rw [bound.order];exact .head _
  have value : z.values idx=p := by rw [bound.values];exact Function.update_self ..
  obtain ⟨row,rd,x,y,_⟩ := bound.mounted.roster.rows idx live
  rw [value] at x y
  have capacity : a.book.next≤2^(j+1) := a.allocated.trans ((Nat.le_succ _).trans room)
  have price := TicketTree.price ok.indexed.index capacity
  refine ⟨t,k,full.mono ?_ ?_,heap,apart,⟨z,_,_,bound.mounted,index,
    W.local_move ready.book index.index rfl rfl bound.kept⟩,?_,?_,idx,bound.address,row,rd,x,y⟩
  · unfold rate
    nlinarith only [price,Nat.zero_le j]
  · have := go.output_size;omega
  · intro i out l q c
    exact (bound.kept i l q c).trans (held i out c)
  · intro i hi out no
    obtain ⟨same,avoid⟩ := ext_.kept i hi out
    have other : i≠ticket := fun eq => avoid (Finset.mem_union_left _ (eq.symm ▸ active))
    have inside : i∈m.heap.keys := by
      rw [eq,Finmap.keys_union];exact Finset.mem_union_left _ (ext_.live hi)
    have ne : i≠idx := Nat.ne_of_lt (Finset.le_sup (f:=Nat.succ) inside)
    have away : i∉z.live := by
      rw [bound.order];exact mt List.mem_cons.mp (not_or.mpr ⟨ne,no⟩)
    exact (bound.untouched i other away).trans same

end Wiring

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
