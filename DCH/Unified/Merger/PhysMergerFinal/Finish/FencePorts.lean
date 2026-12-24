module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TracedPorts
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
namespace Boundary
open Overlay Historical Exchange Set
open DCH.Merger.Physical.PaperReplace.EqualityIndex
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {view : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners view}
  {z : SiteData} {c : Columns} {tab : CandidateTable V}
  {w : History.Guarded τ S V T H L ss us view l r own}


local notation "prev" => storedRows (UpperChain V) rfl
local notation "Y" => EdgeEquality V S L
local notation "C" => PointCertificate V S L

variable {pre post seg : List SiteData} {x : Data}
structure Fence (w : History.Guarded τ S V T H L ss us view l r own) (x : Data)
    (c : Columns) (pre post : List SiteData) : Prop where
  west_hit : west w = true → ∃ z, Starts w c z
  east_hit : east w = true → ∃ z, Stops w c z
  reverse : Reflects τ V S L us c
  include_ : us ⊆ spine x
  plain : ∀ z ∈ spine x, z ∈ ss ∨ z ∈ us
  cut : ∃ seg, spine x = pre ++ (seg ++ post) ∧
    Interval c w.faces.p.point.1 w.faces.q.point.1 seg
  order : Ordered x c

variable (e : Fence w x c pre post)
include e

theorem Fence.left :
    west w = true ↔ ∃ z ∈ pre.getLast?, z.hi.kind = .equality ∧ z.hi.vertex.eval τ = l := by
  obtain ⟨seg,cut,tile⟩ := e.cut
  have lt := w.faces.left.trans w.faces.right
  constructor
  · intro win
    obtain ⟨z,m,pos,kind,hit,_⟩ := e.west_hit win
    exact ⟨z,(boundary_edges e.order cut tile lt (e.include_ m)).1.mpr pos,kind,hit⟩
  rintro ⟨z,hz,kind,hit⟩
  have m : z ∈ spine x := by
    rw [cut]
    exact List.mem_append_left _ (List.mem_of_mem_getLast? hz)
  have pos := (boundary_edges e.order cut tile lt m).1.mp hz
  rcases e.plain z m with s|v
  · obtain ⟨_,p⟩ := partner' w.pair.ordinary s
    have a := PhysMergerStep.matched_vertex p.high
    rw [hit] at a
    exact (Finset.disjoint_left.mp w.facts.oldDis a
      (upperVertices_subset _ (w.facts.valid.old_left_link w.facts.west).1)).elim
  exact west_of_hit e.reverse v pos kind hit

theorem Fence.right :
    east w = true ↔ ∃ z ∈ post.head?, z.lo.kind = .equality ∧ z.lo.vertex.eval τ = r := by
  obtain ⟨seg,cut,tile⟩ := e.cut
  have lt := w.faces.left.trans w.faces.right
  constructor
  · intro win
    obtain ⟨z,m,pos,kind,hit,_⟩ := e.east_hit win
    exact ⟨z,(boundary_edges e.order cut tile lt (e.include_ m)).2.mpr pos,kind,hit⟩
  rintro ⟨z,hz,kind,hit⟩
  have m : z ∈ spine x := by
    rw [cut]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_of_mem_head? hz))
  have pos := (boundary_edges e.order cut tile lt m).2.mp hz
  rcases e.plain z m with s|v
  · obtain ⟨_,p⟩ := partner' w.pair.ordinary s
    have a := PhysMergerStep.matched_vertex p.low
    rw [hit] at a
    exact (Finset.disjoint_left.mp w.facts.oldDis a
      (upperVertices_subset _ (w.facts.valid.old_right_link w.facts.east).2.1)).elim
  exact east_of_hit e.reverse v pos kind hit

end Boundary

end DCH.Unified.Merger.PhysMergerFinal.Finish
