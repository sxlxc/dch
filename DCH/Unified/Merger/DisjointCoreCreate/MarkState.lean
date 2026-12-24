module
public import DCH.Unified.Merger.DisjointCoreCreate.MarkAssemble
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
open TieBookWrapper (Name Split)
open Filter

structure MarkedState (d : Directory) (I : Inputs) (f : Heap) (s : Bank)
    (x : Data) (u : Name) (h : Heap) : Prop where
  part : Split s.heap h f
  body : Assembled x h
  heads : Heads (small s) x
  bases : Bases d I x h
  legal : I.Legal
  sources : ∀ b, (x.lane b).map Loc.point = source I ∅ b
  names : ∀ p ∈ I.visible, ∃ v ∈ x.lane (Tie.leader I ∅ p),
    v.point = real ∅ (Tie.leader I ∅ p) p ∧ v.addr = u p
  order : PublicOrder x.hull I u
  sym : x.hull.map Loc.point = hull I
  projection : ∀ᶠ p in levels, Bridge.Projection x I (painted p I ∅) p
  cuts : ∀ b, (x.cuts b).map Cut.symbolic = cutPlan I b
  marks : ∀ b, Cuts.Marked x b
  blank : ∀ b, ∀ c ∈ x.cuts b, c.hitSites = noHits
  empty : ∀ b, x.archive b = []
  jumps : ∀ b i d, x.jump b i d = none

namespace Relabel

variable {x : Data} {I J : Inputs} {t : Params} {u : Name} (a : Links)

theorem transitions (xs : List Loc) :
    mixed (xs.map (loc a)) = (mixed xs).map (Prod.map (loc a) (loc a)) := by
  cases xs with
  | nil => rfl
  | cons p ps =>
    change mixedFrom (loc a p) (ps.map (loc a)) = (mixedFrom p ps).map _
    induction ps generalizing p with
    | nil => rfl
    | cons q qs ih =>
      rw [List.map_cons,mixedFrom,mixedFrom,ih]
      by_cases e : p.side = q.side
      · rw [ite_eq_left e,ite_eq_left (show (loc a p).side = (loc a q).side from e)]
      rw [ite_eq_right e,ite_eq_right (show (loc a p).side ≠ (loc a q).side from e)];rfl

theorem projection (p : Bridge.Projection x I J t) : Bridge.Projection (data a x) I J t := by
  refine ⟨p.ok,p.nested,p.test,?_,?_,?_,?_,?_⟩
  · rw [all]
    intro v m
    obtain ⟨u,n,rfl⟩ := List.mem_map.mp m
    exact p.pool u n
  · intro b
    rw [data,List.map_map];exact p.lane b
  · rw [all]
    intro v m
    obtain ⟨u,n,rfl⟩ := List.mem_map.mp m
    exact List.mem_map_of_mem (f:=loc a) (p.side u n)
  · rw [all];exact List.map_subset _ p.links
  rw [data,transitions,List.map_map];exact p.edges

theorem order (p : PublicOrder x.hull I u) : PublicOrder (data a x).hull I u := by
  obtain ⟨i,j,k,l,m,n,e,h,q⟩ := p
  refine ⟨i,j,k,loc a l,m,n,e,List.mem_map_of_mem h,?_⟩
  rw [DisjointCoreCreate.ids,hull];exact q

end Relabel
end DCH.Unified.Merger.DisjointCoreCreate
