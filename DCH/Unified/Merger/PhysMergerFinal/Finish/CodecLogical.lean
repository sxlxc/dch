module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecVolume
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecSettled
import Mathlib.Tactic

/-! Deep edits preserve the logical certificate, the cell count and every auxiliary invariant used in charging. -/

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


theorem number_cuts (cert : Certificate τ J x)
    (clean : ((x.cuts d).map Cut.addr).Nodup) : (x.cuts d).length ≤ (x.lane d).length := by
  have sub : (x.cuts d).map Cut.addr ⊆ (x.lane d).filterMap Loc.shortcut := by
    intro i mi
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp mi
    obtain ⟨_,_,_,_,_,_,_,_,cover,_⟩ := (cert.directions d).brackets c m
    exact List.mem_filterMap.mpr cover
  simpa using (clean.length_le_of_subset sub).trans (List.length_filterMap_le ..)

include w
theorem Repaired.logical_candidate
    (pro : Candidate D root I J K G u u' p x y done_ q ll rr win stream)
    (empty : EmptyIndex y) (old : (Traversal.indexed α β).holds x I K) :
    let z := Codec.candidate x y ll rr stream
    Logical z J G u' ∧ TipHistory z J G ∧ (Traversal.indexed α β).holds z J G := by
  have inside := w.prepared.inside
  have legal := inside.call.pivot.2.2.2
  obtain ⟨⟨guard,_⟩,free,_,clean,firm⟩ := old
  obtain ⟨cert,preserved⟩ := w.cert pro guard free
  obtain ⟨τ,c,pad,nest⟩ := (cert.and
    ((TieBookWrapper.padded legal G).and (Seek.nested legal G))).exists
  obtain ⟨_,_,_,graph,_⟩ := inside.layout.physical
  have logic : Logical (Codec.candidate x y ll rr stream) J G u' := by
    refine ⟨legal,w.prepared.model.src,pro.names,(pro.rim.2.1.order inside.call).1,?_,
      cert_capacity c pad nest,Data.bypasses_empty _ empty,w.index,?_,cert⟩
    · intro d
      apply number_cuts c
      change ((y.cuts d).map Cut.addr).Nodup
      rw [w.cuts]
      have nd := (List.nodup_append.mp (List.nodup_append.mp
        (List.nodup_cons.mp graph.graph.unique).2).1).2.1
      have all := nd.sublist (Cut.addr_sub _)
      rw [List.map_append] at all
      cases d
      · exact (List.nodup_append.mp all).1
      exact (List.nodup_append.mp all).2.1
    intro d z site e me est line ml l left r right
    exact w.oriented d site me est ml left right
  have tips : ∀ d, HistoricalTips (Codec.candidate x y ll rr stream) J G d :=
    inside.after_tips (y:=y) w.prepared.model
  refine ⟨logic,⟨tips⟩,⟨preserved,pro.tags,tips⟩,
    w.unanchored free,empty,w.boundaries clean,?_⟩
  have both : (Codec.candidate x y ll rr stream).both = x.both.map (revise ll rr) := by
    rw [Data.both,Data.both,List.map_append]
    rfl
  intro z mz
  rw [both] at mz
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mz
  exact firm v mv

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
