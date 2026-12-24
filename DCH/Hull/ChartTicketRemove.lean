module

public import DCH.Hull.ChartTicketLookup
import Mathlib.Tactic

/-! The physical deletion path looks up the current address, splices
its list neighbors and returns the tombstone. No row is allocated. -/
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

theorem erase_detail (s : Memory K 6) (union : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (ok : W.Entry a v addr d a.book ⟨s.extra,h⟩ scope) (p : Point) (big live) (arg : Argument s p) :
    ∃ t k, W.erase.Runs s t (rate*(j+1)) s.size ∧ t.heap=k ∪ frame ∧ k.Disjoint frame ∧
      W.Rep (a.erase p big live).ret ⟨t.extra,k⟩ scope ∧ W.Preserved s t ∧
      k.keys=h.keys ∧ (∀ i,i∉v.live → k.lookup i=h.lookup i) ∧
      ∃i,t.reg (port 6)=.ptr i ∧ ∃r,k.lookup i=some r ∧ r 0=.scalar p.1 ∧ r 1=.scalar p.2 := by
  obtain ⟨m,go,eq,ready,held,ptr,saved_,_⟩ := W.lookup_runs s union dis ok p live arg
  let i := addr (TicketTree.target a p live).val.1
  obtain ⟨member,value⟩ := ready.indexed.names.hit p live
  obtain ⟨r,rd,x,y,_⟩ := ready.mounted.roster.rows i member
  obtain ⟨u,k,z,run,heap,apart,step⟩ := Roster.delete_runs W.distinct m p big live
    (eq.trans union) dis ready.mounted member value ptr
  have index := ready.indexed.erase step
  have full := Routine.seq_runs (port 0) go (Routine.seq_runs (port 0) run (W.point_runs u))
  have size : m.size=s.size := by simp [Store.size,eq]
  have post : W.Rep (a.erase p big live).ret ⟨u.extra,k⟩ scope :=
    ⟨z,addr,d,step.mounted,index,W.local_move ready.book index.index rfl rfl step.kept⟩
  obtain ⟨row,read,hx,hy,_⟩ := step.untouched.kept _ _ rd
  change v.values i=p at value
  rw [value] at x y
  refine ⟨W.withPoint u,k,full.mono ?_ ?_,heap,apart,?_,?_,step.untouched.keys,
    step.untouched.outside,i,?_,row,read,hx.trans x,hy.trans y⟩
  · unfold TicketTree.issueRate rate
    nlinarith only [Nat.zero_le j]
  · have := run.output_size;omega
  · rw [W.point_extra];exact post
  · intro l out hl hp ha
    rw [W.point_extra]
    exact (step.kept l hl hp ha).trans (held l out)
  · exact (step.kept (W.bank 18) (W.live 18) (W.points 18) (W.arena 18)).trans saved_

end Wiring

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
