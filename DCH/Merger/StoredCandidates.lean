module

public import DCH.Merger.OrdinaryRepair
public import DCH.Splitter.ProtectedSlice
public import DCH.Merger.Initialize
import Mathlib.Tactic

/-! Payload records for the adaptive site's inner splitter. Each record
contains its original point and the two slopes read from its neighbors. The
color callback examines only this payload and the two selected exits. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut}

def Neighbors.siteInput (n : Neighbors) (h : n.Valid S) : SiteInput S := by
  let right := n.next.map (fun q => edgeSlope n.point q)
  let left := n.prev.map (fun p => edgeSlope p n.point)
  refine ⟨n.point,⟨h.vertex,right,left,?_,?_⟩⟩
  · obtain ⟨r⟩ := VertexRays.exists_at h.vertex
    have eq : right=r.toRight := by
      cases next : n.next with
      | none =>
        have bound := h.next_ok
        rw [next] at bound
        cases slope : r.toRight with
        | none => simp [right,next]
        | some m =>
          have out := r.rightEdge
          rw [slope] at out
          obtain ⟨q,hq,gt,_⟩ := out.1
          obtain ⟨_,v,hv,le⟩ := vertex_span_of_inputs hq hq
          exact (gt.not_ge (le.trans (bound v hv))).elim
      | some q =>
        have adj := h.next_ok
        rw [next] at adj
        simp [right,next,r.right_of_adjacent adj]
    rw [eq]; exact r.rightEdge
  · obtain ⟨r⟩ := VertexRays.exists_at h.vertex
    have eq : left=r.toLeft := by
      cases prev : n.prev with
      | none =>
        have bound := h.prev_ok
        rw [prev] at bound
        cases slope : r.toLeft with
        | none => simp [left,prev]
        | some m =>
          have out := r.leftEdge
          rw [slope] at out
          obtain ⟨q,hq,lt,_⟩ := out.1
          obtain ⟨⟨v,hv,le⟩,_⟩ := vertex_span_of_inputs hq hq
          exact (lt.not_ge ((bound v hv).trans le)).elim
      | some p =>
        have adj := h.prev_ok
        rw [prev] at adj
        simp [left,prev,r.left_of_adjacent adj]
    rw [eq]; exact r.leftEdge

def loadCandidates {L : List Point} (base : BaseChain S L) : Slice (SiteInput S) :=
  Slice.ofList ((records none L).pmap Neighbors.siteInput (records_valid base))

theorem loadCandidates_points {L : List Point} (base : BaseChain S L) :
    (loadCandidates base).items.map SiteInput.p=L := by
  rw [loadCandidates,Slice.ofList_items,List.map_pmap]
  simpa only [Neighbors.siteInput,List.pmap_eq_map] using records_points none L

def SiteInput.test (v : SiteInput S) (left right : Option Point) : Bool × Bool :=
  (left.any (fun z => decide (v.p.1 ≤ z.1) || v.ray.toRight.any (fun m => decide (v.p.2+m*(z.1-v.p.1) ≤ z.2))),
   right.any (fun z => decide (z.1 ≤ v.p.1) || v.ray.toLeft.any (fun m => decide (v.p.2+m*(z.1-v.p.1) ≤ z.2))))

theorem SiteInput.test_eq (v : SiteInput S) (left right : Option Point) :
    v.test left right=(decide (siteRed left v),decide (siteBlue right v)) := by
  apply Prod.ext
  · cases left <;> cases ht : v.ray.toRight <;> simp [test,siteRed,rightShadowTest,ht]
  · cases right <;> cases ht : v.ray.toLeft <;> simp [test,siteBlue,leftShadowTest,ht]

structure SliceRows (p q : Point) (s : Slice (SiteInput S)) : Prop where
  ordered : s.items.Pairwise (fun a b => a.p.1 < b.p.1)
  contained : ∀ v ∈ s.items, v.p.1 ∈ Icc p.1 q.1
  complete : ∀ z ∈ upperVertices S, z.1 ∈ Icc p.1 q.1 → ∃ v ∈ s.items, v.p=z

namespace SliceRows

theorem colorsFor {p q : Point} {s : Slice (SiteInput S)} (h : SliceRows p q s) (red blue : Option Point) :
    ∃ c : ProtectedColoring s.size, s.Realizes (fun v => v.test red blue) c := by
  obtain ⟨color,eq⟩ := site_coloring s.items h.ordered red blue
  let c : ProtectedColoring s.size :=
    ⟨⟨color.redEnd.val,by simpa using color.redEnd.isLt⟩,⟨color.beforeBlue.val,by simpa using color.beforeBlue.isLt⟩⟩
  refine ⟨c,fun i hi => ?_⟩
  have val := eq i (by simpa using hi)
  rw [←SiteInput.test_eq,Slice.atIndex _ _ hi] at val
  exact val.symm

theorem colors {p q : SiteEnd S T H} {s : Slice (SiteInput S)} (h : SliceRows p.point q.point s) :
    ∃ c : ProtectedColoring s.size, s.Realizes (fun v => v.test p.redExit q.blueExit) c := h.colorsFor p.redExit q.blueExit

theorem search_covered {p q : SiteEnd S T H} {s : Slice (SiteInput S)} (h : SliceRows p.point q.point s)
    {c : ProtectedColoring s.size} (colors : s.Realizes (fun v => v.test p.redExit q.blueExit) c)
    (finish : ∀ i, ¬c.Uncolored i) :
    ∀ v : SiteInput S, v.p.1 ∈ Icc p.point.1 q.point.1 → siteRed p.redExit v ∨ siteBlue q.blueExit v := by
  intro v range
  obtain ⟨w,hw,same⟩ := h.complete v.p v.ray.vertex range
  obtain ⟨i,hi,atIdx⟩ := List.mem_iff_getElem.mp hw
  have pos : i < s.size := by simpa using hi
  rw [s.atIndex i pos] at atIdx
  obtain ⟨r,b⟩ := Prod.mk.inj ((w.test_eq p.redExit q.blueExit).symm.trans (atIdx ▸ colors i pos))
  have no := finish (i+1)
  have sl := w.ray.directions_congr v.ray same
  simp only [decide_eq_decide,siteRed,siteBlue,rightShadowTest,leftShadowTest,sl.1,sl.2,same] at r b
  by_contra! bad
  obtain ⟨left,right⟩ := bad
  apply no
  exact ⟨lt_of_not_ge (fun z => left (r.mpr z)),le_of_not_gt (fun z => right (b.mpr z))⟩

end SliceRows
end DCH.Merger
