module

public import DCH.Merger.Machine.StationLine

/-! Walk from the low working guard to the high working guard.
The stopping test is address equality. The live interval need not be
copied, sorted, or searched from the head of the archive. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Overlay Cslib.Algorithms.Lean
open scoped Classical

variable {S T V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
variable {a b p q : SiteEnd S V G} {whole : Sites table a b} {part : whole.Local p q}
  {nameAt : SiteEnd S V G → ℕ} {portAt_ : SiteEnd S V G → EndPort}

variable {book : StationStore} {z u : StationNode} {ss : Sites table p q}
local notation "line_" => StationLine book nameAt portAt_
local notation "stored_" => StationNode.Held book nameAt portAt_

/-- Each step charges for the current node, successor link, test,
successor, its three seed fields, a saved frame, allocation and link.
The terminal check also pays for the empty result. -/
def walkTo (h : StationStore) (stop : ℕ) : ℕ → ℕ → TimeM ℕ (Option (List StationSeed))
  | 0,cur => do
    TimeM.tick 8
    pure (if cur=stop then some [] else none)
  | fuel+1,cur => do
    if cur=stop then
      TimeM.tick 8
      pure (some [])
    else
      TimeM.tick 16
      let some row := h cur | return none
      let some next := h row.next | return none
      let later ← walkTo h stop fuel row.next
      pure (later.map (next.seed::·))

theorem walk_exact (line : line_ ss) (fuel : ℕ) (capacity : ss.records.length≤fuel) :
    let out := walkTo book (nameAt q) fuel (nameAt p)
    (∃ seeds,out.ret=some seeds ∧ List.Forall₂ StationSeed.Valid seeds ss.records) ∧
    out.time=16*ss.records.length+8 := by
  induction line generalizing fuel with
  | point p z hold =>
    cases fuel <;> exact ⟨⟨[],by simp [walkTo],.nil⟩,by simp [walkTo,Sites.records]⟩
  | @step p q r c rest x y left right next prev tail ih =>
    obtain ⟨last,final_⟩ := tail.last
    have ne := left.ne final_ (c.width.trans_le rest.order)
    cases fuel with
    | zero => simp [Sites.records] at capacity
    | succ fuel =>
      obtain ⟨⟨out,read_,rows⟩,bill⟩ := ih fuel (by simpa [Sites.records] using capacity)
      have eq : (walkTo book (nameAt r) (fuel+1) (nameAt p)).ret=some (y.seed::out) := by
        simp [walkTo,ne,left.read_,next,right.read_,TimeM.ret_bind,read_]
      refine ⟨⟨_,eq,.cons right.seed rows⟩,?_⟩
      simp [walkTo,ne,left.read_,next,right.read_,TimeM.time_bind,bill,Sites.records]
      omega

/-- Read the exterior endpoint when the test at the working guard
requires it. The unused pointer is never followed. -/
def StationNode.far (h : StationStore) (x : StationNode) (right : Bool) (anchor : ℝ) : Option StationNode :=
  if right then
    if anchor<x.seed.origin.1 then some x else h x.next
  else if x.seed.origin.1<anchor then some x else h x.prev

theorem StationLine.far_left {m : Margin p q} (line : line_ (m.sites table))
    (cur : stored_ q u) (outside : stored_ p z) {anchor : ℝ} (lo : p.point.1<anchor)
    (test : p=q ∨ anchor<q.point.1) : u.far book false anchor=some z := by
  rcases test with rfl|inward
  · have same := cur.unique outside
    rw [same]
    simp [StationNode.far,outside.seed.1,lo]
  cases m with
  | same => exact (lo.asymm inward).elim
  | inverted i j =>
    cases line with
    | step _ x y left right next prev _ =>
      rw [cur.unique right]
      simp only [StationNode.far,Bool.false_eq_true,↓reduceIte,right.seed.1,inward.not_gt,prev,outside.read_]

theorem StationLine.far_right {m : Margin p q} (line : line_ (m.sites table))
    (cur : stored_ p u) (outside : stored_ q z) {anchor : ℝ} (hi : anchor<q.point.1)
    (test : q=p ∨ p.point.1<anchor) : u.far book true anchor=some z := by
  rcases test with rfl|inward
  · have same := cur.unique outside
    rw [same]
    simp [StationNode.far,outside.seed.1,hi]
  cases m with
  | same => exact (hi.asymm inward).elim
  | inverted i j =>
    cases line with
    | step _ x y left right next prev _ =>
      rw [cur.unique left]
      simp only [StationNode.far,↓reduceIte,left.seed.1,inward.not_gt,next,outside.read_]

end DCH.Merger.Physical.PaperReplace.EqualityIndex
