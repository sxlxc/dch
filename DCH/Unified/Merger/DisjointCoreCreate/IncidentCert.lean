module
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentIndex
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

open Archive Incident

def ready (x : Data) := Incident.data (label x) x

theorem unanchored (a : Filled d I f t x u h L) :
    (ready (attach x L)).Unanchored := by
  rw [ready,Incident.unchanged]
  obtain ⟨_,m,_⟩ := a.layout
  exact fun v n => clean m v n

theorem indexing (a : Filled d I f t x u h L) (files : Files (attach x L) g) :
    Indexed (ready (attach x L)) I := by
  obtain ⟨s,m,tab,_⟩ := a.layout
  let y := attach x L
  let l := label y
  have edge : (ownerPairs y).Perm (mixed y.hull) := by
    simp only [ownerPairs,y,attach,Data.both,List.filterMap_append,List.map_append]
    exact a.all
  refine ⟨rfl,fun b => (Relabel.symbolic l y b).trans (m.cuts b),
    fun b => Incident.marks (x:=y) (m.marks b),?_,?_,Incident.perm _ edge,unanchored a,?_,m.jumps,?_⟩
  · intro b z e
    obtain ⟨v,n,rfl⟩ := List.mem_map.mp e
    obtain ⟨_,_,_,_,side,_⟩ := tab b
    obtain ⟨_,⟨_,_,_,pol,_⟩,_⟩ := side.items v n
    exact pol
  · intro z e o own
    rw [ready,allSites] at e
    obtain ⟨v,n,rfl⟩ := List.mem_map.mp e
    obtain ⟨b,k⟩ := group n
    exact ((Incident.facts _ (files.facts b v k)).owner _ own).2
  · constructor
    · intro b z n
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp n
      exact (Incident.facts l (files.facts b v mv)).span
    intro b z n
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp n
    exact (Incident.facts l (files.facts b v mv)).tree.reach
  have valid (b : Bool) := Anchors.faithful (x:=ready y) m.legal b
    ((Relabel.symbolic l y _).trans (m.cuts _))
  filter_upwards [m.projection,valid false,valid true] with τ pr west east
  intro b
  obtain ⟨_,_,_,_,side,_⟩ := tab b
  let J := painted τ I ∅
  let G := (ready y).family τ (!b)
  change List.Forall₂ (Matches τ (J.side b).toFinset (J.side (!b)).toFinset G)
    ((cells I b).map (project τ)) (ordinary ((L b).map (site l)))
  rw [Incident.filter]
  exact Incident.rows _ (side.written pr G (by cases b <;> assumption))

theorem initialTrees (files : Files x g) : InitialTrees (ready x) := by
  intro z e
  rw [ready,allSites] at e
  obtain ⟨v,n,rfl⟩ := List.mem_map.mp e
  obtain ⟨b,k⟩ := group n
  exact (Incident.facts _ (files.facts b v k)).reserve

theorem mapped (m : MarkedState d I f s x u h) (L : Lists) :
    ∀ᶠ τ in levels, Projection (ready (attach x L)) I (painted τ I ∅) τ := by
  filter_upwards [m.projection] with τ good
  have p := Relabel.projection (label (attach x L)) good
  exact ⟨p.ok,p.nested,p.test,p.pool,p.lane,p.side,p.links,p.edges⟩

theorem mass (x : Data) : slots (ready x).both = slots x.both := by
  rw [ready,allSites]
  simp [slots,site,Function.comp_def]

end Log
end DCH.Unified.Merger.DisjointCoreCreate
