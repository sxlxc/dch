module

public import DCH.Merger.ReverseInterval

public import DCH.Merger.Machine.ReverseCrossRead
public import DCH.Merger.Machine.LostEqualityStableEdge
public import DCH.Merger.Machine.ScanRouteProof

/-! The clipped stationary incidence at a raw edge is reused for any
surviving point of that edge. The other alternative is the saved face
outside the edit anchors. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Cslib.Algorithms.Lean Reestablish Overlay OracleArray TreeSplitter
open scoped Classical

variable {S T V : Finset Point} {G K : Finset Shortcut} {tab : CandidateTable T}
local notation "A" => ColumnArray (UpperChain T)
local notation "D" => UpperChain (discretize S K)
local notation "W" => sharpWindows T (discretize S K)
local notation "Bnd" => SiteBand S T G
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "End" => SiteEnd S T G
local notation "Inv" => StoredBand T S K
local notation "Ev" => PhaseEvent T S K
local notation "rows_" => HeldSegment S K tab
variable {encode : SiteEnd S T G → PhaseRef} {raw bands : List (SiteBand S T G)}
local notation "enc" => packetBand encode

open CertificateDifference RepairBatch
variable {h : Storage} {src : Bool→List Physical.Cell} {p : Proposal} {d : Bool} {q : Point}

variable {aux : ReverseFingers} {faces : Point→EndRow}

def RawFinger (aux : ReverseFingers) (K : Finset Shortcut) (S : Finset Point)
    (u w : Physical.Cell) : Prop :=
  ∀q : Point,q.1∈Set.Ioo u.point.1 w.point.1 → q.2=edgeHeight u.point w.point q.1 →
    q∈clippedRegion (upperClosure S) K →
    ∃cur : Cursor (UpperChain (discretize S K)) q.1,∃pair,aux.edge u.addr=some pair ∧
      SourceFace.focus q.1 pair=(cur.before,cur.after)

structure ReverseFingers.Valid (aux : ReverseFingers) (xs : List Physical.Cell)
    (faces : Point→EndRow) (S V : Finset Point) (G K : Finset Shortcut) : Prop where
  edge : ∀u w,Sweep.SourceEdge xs u w → u.point.1<w.point.1 → RawFinger aux K S u w
  old : ∀g : EdgeEquality S V G,∃z,aux.saved (faces g.point).addr=some z ∧
    ∃cur : Cursor (UpperChain (discretize S K)) g.point.1,z.Provides g.point cur

theorem stationary_contact {g : X} (rev : ∀k∈K,k.Local (upperClosure V) (upperClosure S))
    (shrink : upperClosure T⊆upperClosure V) : g.point∈clippedRegion (upperClosure S) K := by
  have outer := closure_mono (show clippedRegion (upperClosure T) G⊆upperClosure T from Set.inter_subset_left)
    (frontier_subset_closure g.facing)
  rw [(isClosed_upperClosure T).closure_eq] at outer
  refine mem_clippedRegion.mpr ⟨g.inner,?_⟩
  intro k m
  rcases le_total g.point.2 (k.height g.point.1) with yes|low
  · exact yes
  exact (rev k m _ (shrink outer) _ g.inner rfl low).elim LT.lt.le And.left

variable {owner : SiteKey→ℕ} {pub : Point→EndRow} {edges : Point→Proposal}
  {view : SpliceView} {l r : Point} {lo hi : ℝ}

theorem ReverseFingers.Valid.read_inside (ready : aux.Valid (src (!d)) faces S V G K)
    (rev : ∀k∈K,k.Local (upperClosure V) (upperClosure S)) (shrink : upperClosure T⊆upperClosure V)
    (g : X) (image : CrossingImage src (edges g.point) g.point)
    (payload : ∀i,HasPayload h ((edges g.point).cells i)) (low : lo<g.point.1) (high : g.point.1<hi) :
    (aux.reader h d).Supplies D (sourceRef owner pub faces edges lo hi (.equality g)) g.point := by
  rw [source_inside _ _ _ _ g low high]
  obtain ⟨pair,col,height⟩ := image.side (!d)
  obtain ⟨cur,slot⟩ := ready.edge _ _ pair (col.1.trans col.2) g.point col height (stationary_contact (g:=g) rev shrink)
  exact ReverseFingers.from_edge image payload cur slot

theorem ReverseFingers.Valid.read_outside {xs : List Physical.Cell}
    (ready : aux.Valid xs faces S V G K) (edit : view.Valid V T)
    (left : view.leftEnd=some l) (right : view.rightEnd=some r) (bracket : lo<l.1 ∧ r.1<hi)
    (g : X) (outside : ¬(lo<g.point.1 ∧ g.point.1<hi)) :
    (aux.reader h d).Supplies D (sourceRef owner pub faces edges lo hi (.equality g)) g.point := by
  have off : view.Outside g.point.1 := by
    by_cases low : lo<g.point.1
    · exact .inr ⟨r,right,bracket.2.trans_le (le_of_not_gt (fun high => outside ⟨low,high⟩))⟩
    exact .inl ⟨l,left,(le_of_not_gt low).trans_lt bracket.1⟩
  rw [source_saved _ _ _ _ _ _ outside]
  exact ReverseFingers.from_face (j:=(faces g.point).addr) rfl (ready.old (previousEdge edit g off))

end DCH.Merger.Physical.PaperReplace.EqualityIndex
