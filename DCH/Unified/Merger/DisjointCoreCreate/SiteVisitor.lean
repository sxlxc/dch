module
public import DCH.Unified.Merger.DisjointCoreCreate.SiteStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Name volume Split)
open Bridge SymbolicCreate
namespace Log

variable {x : Data} {I J : Inputs} {d : Directory} {f h g : Heap} {s t y : Bank}
  {L : Lists} {u : Name} {p q : Loc} {τ : Params}

def due (J : Inputs) (τ : Params) (e : Loc × Loc) :=
  Find.rate*(3*(Find.rank J τ e.2-Find.rank J τ e.1)+2)+154

def Ports (s t : Bank) :=
  ∀ i : Bands.Port, i.val < 9 → i ≠ 4 → i ≠ 5 → Bands.slot t i = Bands.slot s i

structure Pending (s : Bank) (I J : Inputs) (x : Data) (τ : Params) (peak : ℕ)
    (es : List (Loc × Loc)) (t : Bank) (c : ℕ) : Prop where
  state : ∃ L, Tables I x s.heap t L ∧ (es ++ edges L).Perm (mixed x.hull)
  keep : Ports s t
  size : t.size+6*es.length ≤ peak
  cost : c = (es.map (due J τ)).sum

variable {es : List (Loc × Loc)} {peak c : ℕ}

theorem Pending.frame (a : Pending s I J x τ peak es t c)
    (b : Bridge.Frame (small t) (small y)) : Pending s I J x τ peak es y c := by
  obtain ⟨L,tab,e⟩ := a.state
  refine ⟨⟨_,tab.frame b,e⟩,?_,?_,a.cost⟩
  · intro i hi j k
    exact (b.low ⟨i.val,by omega⟩ hi).trans (a.keep i hi j k)
  rw [show y.size = t.size from b.size];exact a.size

theorem visitor (m : MarkedState d I f s x u h) (pr : Projection x I J τ) (peak : ℕ) :
    Visitor Find.visit peak (Pending s I J x τ peak) := by
  refine ⟨fun a => (Nat.le_add_right ..).trans a.size,fun a b => a.frame b.toFrame,?_⟩
  intro t y xs p q qs c a b left
  have ini := a.frame b.toFrame
  obtain ⟨L,tab,perm⟩ := ini.state
  have link : (p,q) ∈ mixed x.hull := perm.subset List.mem_cons_self
  obtain ⟨z,M,go,out,added_,keep⟩ := tab.step m pr link left b.right
  have size := ini.size
  simp only [List.length_cons] at size
  have sz := go.output_size
  have cost := a.cost
  rw [List.map_cons,List.sum_cons] at cost
  refine ⟨z,_,((mixed (q::qs)).map (due J τ)).sum,go.mono le_rfl (by omega),
    ⟨⟨M,out,?_⟩,?_,by omega,rfl⟩,cost.symm.le,?_,keep.right.trans b.right⟩
  · exact (added_.append_left _).trans (List.perm_middle.trans perm)
  · intro i hi j k;exact (keep.port i hi j k).trans (ini.keep i hi j k)
  obtain ⟨l,r,e⟩ := List.append_of_mem (mixed_mem link).2.1
  exact extend (transfer (path_from m.body m.part e) b.path rfl tab.sub) out.sub

end Log
end DCH.Unified.Merger.DisjointCoreCreate
