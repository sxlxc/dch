module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPermutation
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecMeter
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecCapital
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Price
import Mathlib.Tactic

/-! A search returning a surviving old mixed edge must come from its unique old owner. -/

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



variable {jump : Bypasses} {patched : Heap} {reg : Fin WSlate → Word}

include w

theorem Repaired.labelled : Cost.Labelled y := by
  obtain ⟨_,_,rows,_⟩ := w.prepared.logical
  exact Cost.labelled fun d _ m => (Start.Ticket.lane_side (rows d).view m).1

theorem Repaired.chargedEdge (own : o ∈ DisjointCoreFront.owners x)
    (incident : o ∈ incidentOwners x a.pivot)
    (hit : Hit (temp y jump) o l r src dst J G item) :
    ∀ᶠ τ in levels, Cost.ChargedEdge x lo a.pivot hi τ ((reassigned o src dst).edge τ) := by
  have prep := w.prepared
  have lay := prep.inside.layout
  obtain ⟨_,_,_,live,_⟩ := lay.physical
  have mem : [src,dst,o.leftSrc,o.rightSrc] ⊆ y.all := by
    obtain ⟨spec,hs,ht⟩ := hit.spec
    have mem := spec.members
    rw [hs,ht] at mem
    exact mem
  filter_upwards [hit.geometry,w.all_edges,lay.logical.geometry,prep.guard.2.2,
    TieBookWrapper.padded prep.inside.call.pivot.2.2.2 G] with τ here all before now next
  obtain ⟨prev,cert,_⟩ := before
  have use (v : Loc) (m : v ∈ y.all) :
      v.eval τ ∈ ((painted τ J G).side v.side).toFinset := by
    rw [← (now.1 _).full,List.mem_toFinset]
    exact List.mem_map_of_mem (w.labelled v m)
  have label : Source.Label (painted τ J G) ((reassigned o src dst).edge τ) (o.leftSrc.eval τ) :=
    OnHull.label (o:=reassigned o src dst) here.2 next.legal
      (use src (mem (by simp))) (use dst (mem (by simp)))
  intro old m eq
  rcases w.owners m with ⟨_,_,idle⟩|⟨active,_⟩
  · have on_ := all old m
    have kept := w.members m
    rw [idle] at on_ kept
    have same := on_.label next.legal (use _ (kept (by simp))) (use _ (kept (by simp)))
    rw [eq] at same
    have tag := same.unique label next.apart
    have src_eq : old.leftSrc = o.leftSrc :=
      List.inj_on_of_nodup_map (eval_simple prev cert)
        (Placement.ownerEnds live.graph old m).2.2.1 (Placement.ownerEnds live.graph o own).2.2.1 tag
    have same_owner := owner_source_unique (d:=false) live.graph lay.logical m own src_eq
    rw [same_owner]
    exact Finset.mem_union_left _ incident
  exact Finset.mem_union_left _ active

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
