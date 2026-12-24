module
public import DCH.Unified.Merger.DisjointCoreCreate.HitCount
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

open Bridge Overlay
namespace Capacity
variable {x : Data} {I J : Inputs} {b : Bool} {t : Params} {v w : Loc}
  {root : ℕ} {h : Heap} {u : TieBookWrapper.Name}

theorem limit (graph : Graph x root h) (logic : Logical x I ∅ u)
    (pr : Projection x I J t) (e : Evidence x J t b) (v : Loc) :
    (Hits.log (x.archive b) v).length ≤ 4 := by
  by_cases pair : ∃ w, Consecutive (x.lane (!b)) v w
  · obtain ⟨w,adj⟩ := pair
    let m := edgeSlope (v.eval t) (w.eval t)
    let k := (v.eval t).2 - m*(v.eval t).1
    have eq (x : ℝ) : edgeHeight (v.eval t) (w.eval t) x = m*x+k := by
      dsimp [edgeHeight,k,m];ring
    obtain ⟨Q,maxi,all_⟩ := e
    have support (p : Point) (a : p ∈ clippedRegion (upperClosure (J.side (!b)).toFinset)
        (x.family t (!b))) : p.2 ≤ m*p.1+k :=
      (upperEdge_support (adj.eval (pr.chain _)) _ a.1).trans_eq (eq _)
    have side (hi : Bool) : (picked (x.archive b) v hi).length ≤ (rays Q hi m k).card := by
      let ss := picked (x.archive b) v hi
      let f := fun z : SiteData => (z.endAt hi).vertex.eval t
      have facts (z : SiteData) (n : z ∈ ss) :
          z ∈ x.both ∧ (z.endAt hi).kind = .established ∧ (z.endAt hi).vertex ∈ x.lane b ∧
          f z ∈ (rays Q hi m k).image PointCertificate.origin := by
        obtain ⟨mem,hit⟩ := List.mem_filter.mp n
        have hz := of_decide_eq_true hit
        obtain ⟨on_,⟨c,hc,match_⟩,route⟩ := all_ _ mem hi hz.1
        refine ⟨?_,hz.1,on_,Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨hc,?_⟩,match_.2.1.symm⟩⟩
        · cases b
          · exact List.mem_append_left _ mem
          exact List.mem_append_right _ mem
        exact (hit_height pr adj match_ route hz).trans (eq _)
      have nd : (ss.map f).Nodup := by
        apply List.Nodup.map_on _ ((simple graph b).filter _)
        intro a ha z hz same
        obtain ⟨ma,ka,na,_⟩ := facts _ ha
        obtain ⟨mz,kz,nz,_⟩ := facts _ hz
        have nd : ((x.lane b).map (Loc.eval t)).Nodup := by
          rw [pr.chain]
          exact (upperChain_increasing _).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
        have same_ := List.inj_on_of_nodup_map nd na nz same
        exact DisjointCore.Origins.unique graph logic hi _ a ma ⟨ka,same_⟩ z mz ⟨kz,rfl⟩
      have sub : (ss.map f).toFinset ⊆ (rays Q hi m k).image PointCertificate.origin := by
        intro p n
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp n)
        exact (facts z hz).2.2.2
      have le := (Finset.card_le_card sub).trans Finset.card_image_le
      rw [List.toFinset_card_of_nodup nd,List.length_map] at le
      exact le
    rw [count]
    exact (Nat.add_le_add (side true) (side false)).trans (on_support Q maxi m k support)
  have empty : Hits.log (x.archive b) v = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i mem
    obtain ⟨z,n,_,hit⟩ := mem_hitList.mp mem
    have no (d : BoundRec) (m : d ∈ [z.lo,z.hi]) (k : d.hits (fun a _ => a = v)) : False := by
      obtain ⟨_,l,_,a,_,y,_,rfl,rel⟩ := (edge e n m k).2
      exact pair ⟨_,rel⟩
    exact hit.elim (no _ (by simp)) (no _ (by simp))
  simp [empty]

end Capacity

end DCH.Unified.Merger.DisjointCoreCreate
