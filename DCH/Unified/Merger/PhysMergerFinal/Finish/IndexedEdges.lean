module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedHull
public import DCH.Unified.Merger.DisjointCore.Unspaced
import Mathlib.Tactic

/-! The outgoing incident slot distinguishes precisely the mixed edges of the new upper hull. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreBack MergerBands
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace IndexedHull

open Hull (Edge Field PointAt Frame)
variable {x : Data} {j : Bypasses} {s : Mem} {h f g : Heap} {a b c : ℕ}
  {es : List Edge} {zs : List Job}

open PerturbCmp
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {I J : Inputs} {H : Finset Point} {u : Point → ℕ} {t : Params} {l r : Loc}
  {z : Hull.Window} {v : TieBookWrapper.Data} {ps : List Point} {o : OwnerRec}
  {root : ℕ} {y : Data}
  {tab : IncidentTable} {i : IncidentRec}

theorem eval_injective_before (ok : TieBookWrapper.Padded I J) (geo : BareCertificate t J x)
    (ml : l ∈ x.all) (mr : r ∈ x.all) (eq : l.eval t = r.eval t) : l = r := by
  have nd : (x.all.map (Loc.eval t)).Nodup := by
    rw [Data.all,List.map_append,(geo.directions false).source,(geo.directions true).source]
    refine List.nodup_append.mpr ⟨?_,?_,?_⟩
    · change J.left.Nodup
      rw [ok.legal.1];exact (upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e))
    · change J.right.Nodup
      rw [ok.legal.2];exact (upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e))
    intro a ma _ mb rfl
    exact Finset.disjoint_left.mp ok.apart (List.mem_toFinset.mpr ma) (List.mem_toFinset.mpr mb)
  exact List.inj_on_of_nodup_map nd ml mr eq

theorem eval_injective (ok : TieBookWrapper.Padded I J) (geo : Certificate t J x)
    (ml : l ∈ x.all) (mr : r ∈ x.all) (eq : l.eval t = r.eval t) : l = r :=
  eval_injective_before ok geo.bare ml mr eq

theorem owner_at (sk : Graph x root h) (mo : o ∈ owners x) :
    (∃ w, h.lookup o.addr = some (ownerRow o w)) ∧ o.left ∈ x.all ∧ o.right ∈ x.all := by
  obtain ⟨a,m,eq⟩ := List.mem_filterMap.mp mo
  obtain ⟨b,mb⟩ := DisjointCoreCreate.Log.group m
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp mb
  obtain ⟨lk,ml,mr,_⟩ := ((sk.resident b).rows k hk).2.2.2.2 o eq
  exact ⟨⟨_,lk⟩,ml,mr⟩

theorem slot_iff (pos : OwnerSlots x l i) {k : ℕ} :
    i.contactLeft = some k ↔ ∃ o ∈ owners x, o.left = l ∧ o.addr = k := by
  change k ∈ i.contactLeft ↔ _
  rw [←Option.mem_toFinset,pos.left,Finset.mem_image]
  constructor
  · rintro ⟨o,m,e⟩
    obtain ⟨m,eq⟩ := Finset.mem_filter.mp m
    exact ⟨o,List.mem_toFinset.mp m,eq,e⟩
  rintro ⟨o,m,eq,e⟩
  exact ⟨o,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr m,eq⟩,e⟩

theorem via_owner (sk : Graph x root h) (logic : BareLogical x I H u)
    (edge : Consecutive x.hull l r) (mo : o ∈ owners x) (eq : o.left = l) :
    o.right = r := by
  obtain ⟨t,ok,geo,_⟩ := logic.geometry.exists
  have adj := edge.eval (S:=(painted t I H).points) geo.hull
  have bridge := geo.bridges.mem_iff.mp (List.mem_map_of_mem mo)
  have near := ((initialBridges_correct _ ok.legal (o.left.eval t) (o.right.eval t)).mp bridge).1
  rw [eq] at near
  refine eval_injective_before ok geo (owner_at sk mo).2.2 (sk.hull edge.mem.2) ?_
  exact upperVertex_x_injective near.2.1 adj.2.1
    ((near.2.2.2 _ adj.2.1 adj.2.2.1).antisymm (adj.2.2.2 _ near.2.1 near.2.2.1))

theorem via_lane (sk : Graph x root h) (logic : BareLogical x I H u)
    (edge : Consecutive x.hull l r) (pos : OwnerSlots x l i) (vacant : i.contactLeft = none) :
    ∃ b, Consecutive (x.lane b) l r := by
  obtain ⟨t,ok,geo,_⟩ := logic.geometry.exists
  let J := painted t I H
  have adj := edge.eval (S:=J.points) geo.hull
  let b := chooseSide J (r.eval t)
  have ml : l.eval t ∈ J.side b := by
    by_contra no
    have mem := (initialBridges_correct J ok.legal (l.eval t) (r.eval t)).mpr ⟨adj,no⟩
    obtain ⟨o,m,eq⟩ := List.mem_map.mp (geo.bridges.mem_iff.mpr mem)
    have same := eval_injective_before ok geo (owner_at sk m).2.1 (sk.hull edge.mem.1) (congrArg Prod.fst eq)
    have hit := (slot_iff pos).mpr ⟨o,m,same,rfl⟩
    rw [vacant] at hit
    contradiction
  have mr : r.eval t ∈ J.side b := by
    have mem := Finset.mem_union.mp (upperVertices_subset _ adj.2.1)
    simp only [List.mem_toFinset] at mem
    by_cases n : r.eval t ∈ J.left
    · simp [b,chooseSide,Inputs.side,n]
    simpa [b,chooseSide,Inputs.side,n] using mem.resolve_left n
  have sub : (J.side b).toFinset ⊆ J.points := by
    cases b
    · exact Finset.subset_union_left
    exact Finset.subset_union_right
  have arc := adjacent_persists adj (upperClosure_mono sub)
    (List.mem_toFinset.mpr ml) (List.mem_toFinset.mpr mr)
  have chain := (geo.directions b).source.trans (ok.legal.side_canonical b)
  obtain ⟨p,q,near,ep,eq⟩ := from_adjacent chain arc
  obtain rfl := eval_injective_before ok geo (inAll near.mem.1) (sk.hull edge.mem.1) ep
  obtain rfl := eval_injective_before ok geo (inAll near.mem.2) (sk.hull edge.mem.2) eq
  exact ⟨b,near⟩

end IndexedHull

end DCH.Unified.Merger.PhysMergerFinal.Finish
