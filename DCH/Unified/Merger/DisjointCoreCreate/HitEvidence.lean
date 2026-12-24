module
public import DCH.Unified.Merger.DisjointCoreCreate.HitWitness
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

open Bridge SymbolicCreate Archive Anchors
open DCH.JoinDelete.Physical (Directory)
namespace Log
open Incident Capacity
variable {x : Data} {I J : Inputs} {d : Directory} {f h : Heap} {t : Bank}
  {L : Lists} {u : TieBookWrapper.Name} {τ : Params}

theorem evidence (a : Filled d I f t x u h L) (pr : Projection x I J τ) (b : Bool)
    (faith : Faithful I b τ (J.side b).toFinset (J.side (!b)).toFinset
      ((ready (attach x L)).family τ (!b))) :
    Evidence (ready (attach x L)) J τ b := by
  obtain ⟨_,_,tab,_⟩ := a.layout
  obtain ⟨Q,maxi,rel⟩ := faith
  refine ⟨_,maxi,?_⟩
  intro z n hi est
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp n
  obtain ⟨_,_,_,_,side,_⟩ := tab b
  obtain ⟨_,⟨_,_,_,_,entry⟩,_⟩ := side.items v mv
  rcases entry with own | ⟨g,r,cell⟩
  · obtain ⟨o,_,_,ok,_⟩ := own
    obtain ⟨_,_,_,_,lo,up,_⟩ := ok.lines
    cases hi
    · change v.lo.kind = .established at est
      rw [lo] at est
      contradiction
    change v.hi.kind = .established at est
    rw [up] at est
    contradiction
  obtain ⟨_,_,_,_,win,ins⟩ := cell.install
  obtain ⟨_,layers,_⟩ := ins.rows
  obtain ⟨_,_,_,_,_,left,right⟩ := layers.split
  cases hi
  · exact witness (L:=L) pr win.low left est maxi rel
  exact witness (L:=L) pr win.high right est maxi rel

end Log
namespace Capacity
variable {x : Data} {J : Inputs} {b : Bool} {t : Params} {z : SiteData} {v : Loc}

theorem routes (e : Evidence x J t b) (n : z ∈ x.archive b) (d : BoundRec)
    (m : d ∈ [z.lo,z.hi]) (k : d.kind = .established) : ∀ l ∈ d.line, Routed x b l := by
  obtain ⟨_,_,all_⟩ := e
  rcases List.mem_cons.mp m with rfl|m
  · exact (all_ z n false k).2.2
  obtain rfl := List.mem_singleton.mp m
  exact (all_ z n true k).2.2

theorem present (e : Evidence x J t b) (n : z ∈ x.archive b) (hi : Bool)
    (k : (z.endAt hi).kind = .established) : ∃ l ∈ (z.endAt hi).line, l.hitA.isSome ∧ ∀ v ∈ l.hitA, v ∈ x.all := by
  obtain ⟨_,_,all_⟩ := e
  obtain ⟨_,⟨_,_,_,_,l,m,_⟩,r⟩ := all_ z n hi k
  obtain ⟨v,one,mv,_⟩ := r l m
  exact ⟨_,m,by rw [one];rfl,by rw [one];simpa using inAll mv⟩

theorem edge (e : Evidence x J t b) (n : z ∈ x.archive b)
    {d : BoundRec} (m : d ∈ [z.lo,z.hi]) (k : d.hits (fun a _ => a = v)) :
    v ∈ x.lane (!b) ∧ d.hits (x.segment (!b) v) := by
  obtain ⟨est,l,lk,a,one,w,two,rfl⟩ := k
  obtain ⟨u,eq,mem,adj⟩ := routes e n _ m est _ lk
  obtain rfl := Option.some.inj (eq.symm.trans one)
  exact ⟨mem,est,l,lk,u,one,w,two,rfl,adj w two⟩

end Capacity

end DCH.Unified.Merger.DisjointCoreCreate
