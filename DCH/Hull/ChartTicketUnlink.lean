module

public import DCH.Hull.ChartTicketOwner
public import DCH.Hull.ChartTicketRemove
import Mathlib.Tactic

/-! The actual deletion lookup already found the historical ticket. Splicing out its roster row leaves that ticket in bank register five. -/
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



theorem Wiring.erase_ticket (W : Wiring K) (s : Memory K 6) (union : s.heap=h ∪ frame)
    (dis : h.Disjoint frame) (ok : W.Entry a v addr d a.book ⟨s.extra,h⟩ scope)
    (p : Point) (big live) (arg : Argument s p) {t : Memory K 6} {x y : ℕ}
    (run : W.erase.Runs s t x y) :
    let b := (a.erase p big live).ret
    ∃k z i,t.heap=k ∪ frame ∧ k.Disjoint frame ∧ W.Entry b z addr d b.book ⟨t.extra,k⟩ scope ∧
      Uptake h k v.live z.live d d ∧ t.extra (W.bank 5)=.ptr i ∧ i∈d.ids ∧ d.coord i=p := by
  obtain ⟨m,go,eq,ready,_,ptr,_,i,mem,coord,saved_⟩ := W.lookup_runs s union dis ok p live arg
  obtain ⟨member,value⟩ := ready.indexed.names.hit p live
  obtain ⟨u,k,z,remove,heap,apart,step⟩ := Roster.delete_runs W.distinct m p big live
    (eq.trans union) dis ready.mounted member value ptr
  have index := ready.indexed.erase step
  have full := Routine.seq_runs (port 0) go (Routine.seq_runs (port 0) remove (W.point_runs u))
  have same : t=W.withPoint u := same_output run full
  subst t
  refine ⟨k,z,i,heap,apart,?_,⟨?_,?_⟩,?_,mem,coord⟩
  · rw [W.point_extra]
    exact ⟨step.mounted,index,W.local_move ready.book index.index rfl rfl step.kept⟩
  · intro l _ off absent
    refine ⟨step.untouched.outside l absent,off,?_⟩
    rw [step.order];exact fun m => absent (List.mem_of_mem_erase m)
  · intro l hit
    refine ⟨hit,rfl,?_⟩
    intro r rd
    obtain ⟨row,read,_,_,link,_⟩ := step.untouched.kept _ _ rd
    exact ⟨row,read,link⟩
  · rw [W.point_extra]
    exact (step.kept (W.bank 5) (W.live 5) (W.points 5) (W.arena 5)).trans saved_

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Registry
