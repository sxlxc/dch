module
public import DCH.Unified.Merger.DisjointCoreBack.Bands
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DisjointCoreCreate PerturbCmp Filter
open TieBookWrapper (Padded)
open MergerInit.Machine CertRefine.PerturbBridge

private def label (t : Params) (p : Loc) : SourceTag := ⟨p.eval t,!p.side,p.side⟩

private theorem transitions (t : Params) (p : Loc) (ps : List Loc) :
    (mixedFrom p ps).map (evalEdge t) =
      bridgesFrom (some (label t p)) (ps.map (label t)) := by
  induction ps generalizing p with
  | nil => rfl
  | cons q qs ih =>
    cases a : p.side <;> cases b : q.side <;>
      simp [mixedFrom,bridgesFrom,incoming,ih,label,evalEdge,a,b]

variable {x : Data} {I J : Inputs} {t : Params} {r : ℕ} {h : Heap}

structure Shape (x : Data) (I J : Inputs) (t : Params) : Prop where
  nested : ∃ a b, Rim.Nested J.left.toFinset J.right.toFinset a b
  pool : ∀ v ∈ x.all, v.point ∈ activePool I.points
  lane : ∀ b, (x.lane b).map (Loc.eval t) = J.side b
  rim : ∃ l m n : List Loc, x.hull = l ++ m ++ n ∧
    J.visible = l.map (Loc.eval t) ++ m.map (Loc.eval t) ++ n.map (Loc.eval t)

theorem Shape.visible (a : Shape x I J t) : x.hull.map (Loc.eval t) = J.visible := by
  obtain ⟨l,m,n,e,f⟩ := a.rim
  rw [e,f,List.map_append,List.map_append]

theorem Shape.project_of_lanes (a : Shape x I J t)
    (side : ∀ {v : Loc} {b}, v ∈ x.lane b → v.side = b)
    (hull : x.hull ⊆ x.all)
    (pad : Padded I J) (test : Tests I.points t) : Bridge.Projection x I J t := by
  have live (v : Loc) (m : v ∈ x.all) : v ∈ x.lane v.side := by
    rcases List.mem_append.mp m with l|k
    · rw [side (b:=false) l];exact l
    rw [side (b:=true) k];exact k
  refine ⟨pad,a.nested,test,a.pool,a.lane,live,hull,?_⟩
  have eq : (staticUnion J.left J.right).1 = J.visible :=
    staticUnion_correct _ _ (pad.legal.1 ▸ (upperChain_increasing _).imp (fun lt => lt.le))
      (pad.legal.2 ▸ (upperChain_increasing _).imp (fun lt => lt.le))
  have tags : J.visible.map (SourceTag.ofPoint J) = x.hull.map (label t) := by
    rw [← a.visible,List.map_map]
    apply List.map_congr_left
    intro v m
    have hit : v.eval t ∈ J.side v.side := by
      rw [← a.lane];exact List.mem_map_of_mem (live v (hull m))
    cases e : v.side <;> rw [e] at hit
    · change v.eval t ∈ J.left at hit
      have no : v.eval t ∉ J.right := fun k =>
        Finset.disjoint_left.mp pad.apart (List.mem_toFinset.mpr hit) (List.mem_toFinset.mpr k)
      simp [SourceTag.ofPoint,label,e,hit,no]
    change v.eval t ∈ J.right at hit
    have no : v.eval t ∉ J.left := fun k =>
      Finset.disjoint_left.mp pad.apart (List.mem_toFinset.mpr k) (List.mem_toFinset.mpr hit)
    simp [SourceTag.ofPoint,label,e,hit,no]
  simp only [initialBridges,eq,(annotate_correct J pad.legal).1,tags]
  cases x.hull with
  | nil => rfl
  | cons p ps => exact transitions t p ps

theorem Shape.project (a : Shape x I J t) (graph : Graph x r h)
    (pad : Padded I J) (test : Tests I.points t) : Bridge.Projection x I J t := by
  apply a.project_of_lanes _ graph.hull pad test
  intro v b m
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp m
  exact ((graph.lanes b).cells k hk).1

end DCH.Unified.Merger.DisjointCoreBack
