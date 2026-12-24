module
public import DCH.Unified.Merger.DisjointCoreCreate.HitTargets
public import DCH.Unified.Merger.DisjointCore.HitIndex
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate.Log
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical


open DisjointCore Archive Incident
open DCH.JoinDelete.Physical (Directory)
variable {x : Data} {I : Inputs} {d : Directory} {f h : Heap} {t : Bank}
  {L : Lists} {u : TieBookWrapper.Name}

open PerturbCmp
/-- Relabeling preserves the consecutive pair witnessed by the initial slider. -/
theorem originalHits (a : Filled d I f t x u h L) : OriginalHits (ready (attach x L)) := by
  obtain ⟨_,m,_,_⟩ := a.layout
  let y := ready (attach x L)
  have valid (b : Bool) := Anchors.faithful (x:=y) m.legal b
    ((Relabel.symbolic (label (attach x L)) (attach x L) _).trans (m.cuts _))
  obtain ⟨τ,pr,west,east⟩ := (m.projection.and ((valid false).and (valid true))).exists
  intro b z n k e est l lk v ha w hb
  have ev : Capacity.Evidence y (painted τ I ∅) τ b := evidence a pr b (by cases b <;> assumption)
  obtain ⟨q,eq,_,adj⟩ := Capacity.routes ev n k e est _ lk
  obtain rfl := Option.some.inj (eq.symm.trans ha)
  exact adj _ hb

theorem seeded (a : Filled d I f t x u h L) {root : ℕ} {g : Heap}
    (pub : Published d I u (ready (attach x L)) root g) : Hits.Seed (ready (attach x L)) := by
  obtain ⟨s,m,_,_⟩ := a.layout
  let y := ready (attach x L)
  obtain ⟨graph,logic,_⟩ := pub
  have valid (b : Bool) := Anchors.faithful (x:=y) m.legal b
    ((Relabel.symbolic (label (attach x L)) (attach x L) _).trans (m.cuts _))
  obtain ⟨τ,cert,pr,pr',west,east⟩ := (logic.cert.and (m.projection.and
    ((mapped m L).and ((valid false).and (valid true))))).exists
  have ev (b : Bool) : Capacity.Evidence y (painted τ I ∅) τ b :=
    evidence a pr b (by cases b <;> assumption)
  constructor
  · rfl
  · intro z n hi k
    obtain ⟨b,mem⟩ := group n
    exact Capacity.present (ev b) mem hi k
  · intro v n
    obtain ⟨b,mem⟩ : ∃ b, v ∈ y.lane b :=
      (List.mem_append.mp n).elim (fun l => ⟨false,l⟩) (fun r => ⟨true,r⟩)
    rw [Capacity.full ev graph mem]
    exact Capacity.limit graph logic pr' (ev _) v
  · exact fun b v n => Capacity.segment ev graph n
  intro b c n
  refine ⟨?_,Capacity.shortcut ev pr' cert n⟩
  obtain ⟨w,k,rfl⟩ := List.mem_map.mp n
  exact m.blank b w k

end DCH.Unified.Merger.DisjointCoreCreate.Log
