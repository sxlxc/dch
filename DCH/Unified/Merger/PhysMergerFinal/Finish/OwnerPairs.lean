module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedEdges
public import DCH.Unified.Merger.DisjointCoreFront.Contacts
import all DCH.Unified.Merger.DisjointCoreBack.Projection
import Mathlib.Tactic

/-! A list of owners is the physical mixed-edge permutation once its endpoints
are on the lanes and its evaluated list gives the geometric bridges. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront
open DisjointCoreCreate.Archive (ownerPairs)
variable {J : Inputs} {t : Params}

theorem mixed_of_layout (pad : TieBookWrapper.Padded I J)
    (lane : ∀ b, (x.lane b).map (Loc.eval t) = J.side b)
    (live : ∀ v ∈ x.all, v ∈ x.lane v.side)
    (hull : x.hull ⊆ x.all) (order : x.hull.map (Loc.eval t) = J.visible) :
    (mixed x.hull).map (evalEdge t) = (initialBridges J.left J.right).1 := by
  have eq : (staticUnion J.left J.right).1 = J.visible :=
    staticUnion_correct _ _ (pad.legal.1 ▸ (upperChain_increasing _).imp (fun lt => lt.le))
      (pad.legal.2 ▸ (upperChain_increasing _).imp (fun lt => lt.le))
  have tags : J.visible.map (SourceTag.ofPoint J) = x.hull.map (DisjointCoreBack.label t) := by
    rw [← order,List.map_map]
    apply List.map_congr_left
    intro v m
    have hit : v.eval t ∈ J.side v.side := by
      rw [← lane];exact List.mem_map_of_mem (live v (hull m))
    cases e : v.side <;> rw [e] at hit
    · change v.eval t ∈ J.left at hit
      have no : v.eval t ∉ J.right := fun k =>
        Finset.disjoint_left.mp pad.apart (List.mem_toFinset.mpr hit) (List.mem_toFinset.mpr k)
      simp [SourceTag.ofPoint,DisjointCoreBack.label,e,hit,no]
    change v.eval t ∈ J.right at hit
    have no : v.eval t ∉ J.left := fun k =>
      Finset.disjoint_left.mp pad.apart (List.mem_toFinset.mpr k) (List.mem_toFinset.mpr hit)
    simp [SourceTag.ofPoint,DisjointCoreBack.label,e,hit,no]
  simp only [initialBridges,eq,(annotate_correct J pad.legal).1,tags]
  cases x.hull with
  | nil => rfl
  | cons p ps => exact DisjointCoreBack.transitions t p ps

theorem owner_pairs_of_eval (pad : TieBookWrapper.Padded I J)
    (lane : ∀ b, (x.lane b).map (Loc.eval t) = J.side b)
    (live : ∀ v ∈ x.all, v ∈ x.lane v.side)
    (hull : x.hull ⊆ x.all) (order : x.hull.map (Loc.eval t) = J.visible)
    (members : ∀ o ∈ owners x, o.left ∈ x.all ∧ o.right ∈ x.all)
    (events : ((owners x).map (OwnerRec.edge t)).Perm (initialBridges J.left J.right).1) :
    (ownerPairs x).Perm (mixed x.hull) := by
  have same := mixed_of_layout pad lane live hull order
  have one : ((ownerPairs x).map (evalEdge t)).Perm (initialBridges J.left J.right).1 := by
    rw [ownerPairs,List.map_map]
    exact events
  have nd := List.Nodup.of_map _ (bridge_contacts pad.legal false)
  have simple : (x.all.map (Loc.eval t)).Nodup := by
    rw [Data.all,List.map_append,lane,lane]
    refine List.nodup_append.mpr ⟨?_,?_,?_⟩
    · rw [pad.legal.side_canonical]
      exact (upperChain_increasing _).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
    · rw [pad.legal.side_canonical]
      exact (upperChain_increasing _).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
    intro a ma b mb eq
    subst b
    exact Finset.disjoint_left.mp pad.apart (List.mem_toFinset.mpr ma) (List.mem_toFinset.mpr mb)
  have aligned {a b : Loc × Loc} (ma : a ∈ ownerPairs x) (mb : b ∈ mixed x.hull)
      (eq : evalEdge t a = evalEdge t b) : a = b := by
    obtain ⟨o,mo,rfl⟩ := List.mem_map.mp ma
    obtain ⟨l,r,m⟩ := show ∃ l r, (l,r) = b from ⟨b.1,b.2,rfl⟩
    subst b
    obtain ⟨ol,or⟩ := members o mo
    obtain ⟨el,er,_⟩ := Bridge.mixed_mem mb
    obtain ⟨left,right⟩ := Prod.mk.inj eq
    exact Prod.ext (List.inj_on_of_nodup_map simple ol (hull el) left)
      (List.inj_on_of_nodup_map simple or (hull er) right)
  have two := one.trans (List.Perm.of_eq same.symm)
  apply (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ (one.nodup_iff.mpr nd))
    (List.Nodup.of_map (evalEdge t) (same.symm ▸ nd))).mpr
  intro a
  constructor
  · intro ma
    obtain ⟨b,mb,eq⟩ := List.mem_map.mp (two.mem_iff.mp (List.mem_map_of_mem ma))
    rwa [aligned ma mb eq.symm]
  intro mb
  obtain ⟨b,ma,eq⟩ := List.mem_map.mp (two.mem_iff.mpr (List.mem_map_of_mem mb))
  rwa [←aligned ma mb eq]

theorem owner_pairs_of_graph (graph : Graph x root h) (cert : Certificate t J x)
    (pad : TieBookWrapper.Padded I J) : (ownerPairs x).Perm (mixed x.hull) := by
  refine owner_pairs_of_eval pad (fun d => (cert.directions d).source) ?_ graph.hull cert.hull
    (fun _ m => (IndexedHull.owner_at graph m).2) cert.bridges
  intro v m
  rcases List.mem_append.mp m with n|n
  · rwa [lane_side graph (b:=false) n]
  rwa [lane_side graph (b:=true) n]

end DCH.Unified.Merger.PhysMergerFinal.Finish
