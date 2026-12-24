module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecLabels
import Mathlib.Tactic

/-! The sources establish a bijection between the old and new physical owner lists and the corresponding geometric bridge lists. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


namespace Source
theorem exchange {xs : List OwnerRec} {f g : OwnerRec → Point × Point} {source : OwnerRec → Point}
    (past : (xs.map f).Perm (initialBridges A.left A.right).1)
    (old : ∀ o ∈ xs, Label A (f o) (source o))
    (new : ∀ o ∈ xs, Label B (g o) (source o))
    (prev : TieBookWrapper.Padded I A) (next : TieBookWrapper.Padded J B)
    (gp : GeneralPosition B.points)
    (small : ∃ p q, Rim.Nested B.left.toFinset B.right.toFinset p q) (stable : NoNew A B) :
    (xs.map g).Perm (initialBridges B.left B.right).1 := by
  have prior := past.nodup_iff.mpr (List.Nodup.of_map _ (bridge_contacts prev.legal false))
  have fresh : (xs.map g).Nodup := by
    apply prior.of_map.map_on
    intro o m u n eq
    have l := new _ m
    rw [eq] at l
    have same := l.unique (new _ n) next.apart
    have k := old _ m
    rw [same] at k
    exact List.inj_on_of_nodup_map prior m n (k.determined (old _ n))
  apply (List.perm_ext_iff_of_nodup fresh (List.Nodup.of_map _ (bridge_contacts next.legal false))).mpr
  intro e
  constructor
  · intro me
    obtain ⟨o,m,rfl⟩ := List.mem_map.mp me
    have a := new _ m
    obtain ⟨d,l,r,_⟩ := a.event
    exact Start.Ticket.mixed next (by rw [Start.Ticket.sides];exact a.edge) l r
  intro me
  obtain ⟨a,mark⟩ := initial next gp me
  obtain ⟨u,mu,was⟩ := mark.before prev small stable
  obtain ⟨o,m,rfl⟩ := List.mem_map.mp (past.mem_iff.mpr mu)
  have key := was.unique (old _ m) prev.apart
  rw [key] at mark
  exact List.mem_map.mpr ⟨o,m,(new _ m).determined mark⟩
end Source

theorem OnHull.label (on_ : OnHull o τ A) (ok : A.Legal)
    (l : o.left.eval τ ∈ (A.side o.left.side).toFinset)
    (r : o.right.eval τ ∈ (A.side o.right.side).toFinset) :
    Source.Label A (o.edge τ) (o.leftSrc.eval τ) := by
  obtain ⟨⟨opp,e⟩,hit⟩ := on_
  rw [opp] at e r
  exact ⟨((initialBridges_correct _ ok _ _).mp hit).1,_,l,r,_,e⟩

include w

theorem Repaired.members (mo : o ∈ DisjointCoreFront.owners x) :
    [(reowner ll rr o).left,(reowner ll rr o).right,o.leftSrc,o.rightSrc] ⊆ y.all := by
  rcases w.owners mo with ⟨l,r,eq⟩|⟨_,_,_,_,_,_,_,hit,eq⟩
  · rw [eq]
    have prep := w.prepared
    obtain ⟨_,_,_,live,_⟩ := prep.inside.layout.physical
    obtain ⟨a,b⟩ := old_contacts live.graph mo
    obtain ⟨u,v,past⟩ := pick_quartet prep.inside.layout mo
    have now := prep.inside.quartet prep.model mo past
    simp only [List.cons_subset,List.nil_subset,and_true]
    exact ⟨inAll (retain prep.model a l),inAll (retain prep.model b r),
      inAll now.left.mem.1,inAll now.right.mem.2⟩
  rw [eq]
  obtain ⟨spec,hs,ht⟩ := hit.spec
  have mem := spec.members
  rw [hs,ht] at mem
  exact mem

theorem Repaired.all_edges :
    ∀ᶠ τ in levels, ∀ o ∈ DisjointCoreFront.owners x, OnHull (reowner ll rr o) τ (painted τ J G) :=
  (eventually_all_finite (DisjointCoreFront.owners x).finite_toSet).mpr fun _ m => w.edge m

theorem Repaired.bridges :
    ∀ᶠ τ in levels,
      ((DisjointCoreFront.owners (Codec.candidate x y ll rr stream)).map (OwnerRec.edge τ)).Perm
        (initialBridges (painted τ J G).left (painted τ J G).right).1 := by
  have prep := w.prepared
  have lay := prep.inside.layout
  obtain ⟨_,_,_,live,_⟩ := lay.physical
  obtain ⟨_,_,rows,_⟩ := prep.logical
  have ok := prep.inside.call.pivot.2.2.2
  filter_upwards [w.all_edges,lay.logical.geometry,TieBookWrapper.padded ok G,
    prep.inside.call.geometry,Seek.nested ok G,prep.noNew,prep.guard.2.2]
    with τ all old next edit small stable now
  obtain ⟨prev,cert,_⟩ := old
  rw [owners_candidate,List.map_map]
  apply Source.exchange (source:=fun o => o.leftSrc.eval τ) cert.bridges _ _
    prev next edit.1.after small stable
  · intro o mo
    obtain ⟨l,r⟩ := old_contacts live.graph mo
    have use (v) (m : v ∈ x.lane v.side) :
        v.eval τ ∈ ((painted τ I K).side v.side).toFinset := by
      rw [← (cert.directions _).source,List.mem_toFinset]
      exact List.mem_map_of_mem m
    obtain ⟨z,m,own⟩ := List.mem_filterMap.mp mo
    exact OnHull.label ⟨cert.sources z m o own,cert.bridges.mem_iff.mp
      (List.mem_map_of_mem (List.mem_filterMap.mpr ⟨z,m,own⟩))⟩ prev.legal (use _ l) (use _ r)
  intro o mo
  have use (v : Loc) (m : v ∈ y.all) :
      v.eval τ ∈ ((painted τ J G).side v.side).toFinset := by
    have lane : v ∈ y.lane v.side := by
      rcases List.mem_append.mp m with m|m
      · rw [(Start.Ticket.lane_side (rows false).view m).1];exact m
      rw [(Start.Ticket.lane_side (rows true).view m).1];exact m
    rw [← (now.1 _).full,List.mem_toFinset]
    exact List.mem_map_of_mem lane
  have sub := w.members mo
  have left : (reowner ll rr o).leftSrc = o.leftSrc := reowner_sources _ _ _ false
  rw [←left]
  exact (all o mo).label next.legal (use _ (sub (by simp))) (use _ (sub (by simp)))

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
