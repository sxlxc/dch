module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexHits
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace FourHits
open Overlay Historical DisjointCoreCreate
open DisjointCoreCreate.Capacity (on_support_disjoint rays second_height)
open HitBalance (Edge edge slots)
open Exchange (inside Record)
open SpineCore.Seek (recorded row_of)
open GuardIndex (selected_mem)
variable {S T : Finset Point} {G K : Finset Shortcut} {τ : Params} {ss us : List SiteData}
  {x : Data} {I J : Inputs} {d : Bool}
  {e : HitBalance.Edge} {l r : Loc} {a : SiteData} {b : BoundRec}
local notation "Cert" => PointCertificate S T G

def onEdge (e : HitBalance.Edge) (hi : Bool) (ss : List SiteData) :=
  ss.filter fun z => decide ((z.endAt hi).hits e)

theorem count (ss : List SiteData) (e : HitBalance.Edge) : (hitList ss e).length =
    (onEdge e true ss).length + (onEdge e false ss).length := by
  induction ss with
  | nil => rfl
  | cons z ss ih =>
    rw [HitBalance.add,ih]
    simp only [onEdge,List.filter_cons,SiteData.endAt,HitBalance.unitHit,
      Bool.false_eq_true,ite_true,ite_false,decide_eq_true_eq]
    split_ifs <;> simp <;> omega

theorem payload {q : Cert} {hi : Bool} (matched : b.matches τ hi (.selected q))
    (hit : b.hits e) :
    ∃ u v, e u v ∧ ((u.eval τ).1 < (v.eval τ).1 →
      (if hi then q.left else q.right).2 = edgeHeight (u.eval τ) (v.eval τ) (if hi then q.left else q.right).1) := by
  obtain ⟨_,_,z,m,_,_,a,u,exit⟩ := matched
  obtain ⟨_,w,k,l,h,r,f,both⟩ := hit
  obtain rfl := Option.some.inj (m.symm.trans k)
  obtain rfl := Option.some.inj (u.symm.trans h)
  change z.hitB = some r at f
  rw [f] at exit
  refine ⟨a,r,both,?_⟩
  intro lt
  rw [←exit.2]
  exact second_height lt exit.1

def Origins (τ : Params) (ss : List SiteData) :=
  ∀ hi : Bool, ∀ a ∈ ss, (a.endAt hi).kind = .established →
    ∀ b ∈ ss, (b.endAt hi).kind = .established →
    (a.endAt hi).vertex.eval τ = (b.endAt hi).vertex.eval τ → a = b

def Selected (τ : Params) (ss : List SiteData) (Q : Finset Cert) :=
  ∀ a ∈ ss, ∀ hi, (a.endAt hi).kind = .established →
    ∃ c ∈ Q, (a.endAt hi).matches τ hi (.selected c)

def Support (T : Finset Point) (G : Finset Shortcut) (τ : Params) (e : HitBalance.Edge) :=
  ∃ m k : ℝ, (∀ p ∈ clippedRegion (upperClosure T) G, p.2 ≤ m*p.1+k) ∧
    ∀ v w, e v w → (v.eval τ).1 < (w.eval τ).1 ∧
      ∀ y, edgeHeight (v.eval τ) (w.eval τ) y = m*y+k

theorem limit {Q : Finset Cert} (apart : (↑Q : Set Cert).PairwiseDisjoint PointCertificate.interval)
    (match_ : Selected τ ss Q) (nd : ss.Nodup) (orig : Origins τ ss)
    (support : Support T G τ e) : (hitList ss e).length ≤ 4 := by
  obtain ⟨m,k,above,all⟩ := support
  have side (hi : Bool) : (onEdge e hi ss).length ≤ (rays Q hi m k).card := by
    let f := fun a : SiteData => (a.endAt hi).vertex.eval τ
    have facts (z : SiteData) (n : z ∈ onEdge e hi ss) :
        z ∈ ss ∧ (z.endAt hi).kind = .established ∧
        f z ∈ (rays Q hi m k).image PointCertificate.origin := by
      obtain ⟨mem,hit⟩ := List.mem_filter.mp n
      have hz := of_decide_eq_true hit
      obtain ⟨c,hc,good⟩ := match_ _ mem hi hz.1
      refine ⟨mem,hz.1,Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨hc,?_⟩,good.2.1.symm⟩⟩
      obtain ⟨v,w,link,on_⟩ := payload good hz
      exact (on_ (all _ _ link).1).trans ((all _ _ link).2 _)
    have simple : ((onEdge e hi ss).map f).Nodup := by
      apply List.Nodup.map_on _ (nd.filter _)
      intro a ha z hz
      exact orig hi _ (facts _ ha).1 (facts _ ha).2.1 _ (facts _ hz).1 (facts _ hz).2.1
    have sub : ((onEdge e hi ss).map f).toFinset ⊆ (rays Q hi m k).image PointCertificate.origin := by
      intro p n
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp n)
      exact (facts z hz).2.2
    have le := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [List.toFinset_card_of_nodup simple,List.length_map] at le
    exact le
  rw [count]
  exact (Nat.add_le_add (side true) (side false)).trans (on_support_disjoint Q apart m k above)

end FourHits

end DCH.Unified.Merger.PhysMergerFinal.Finish
