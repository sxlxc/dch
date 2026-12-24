module

public import DCH.Merger.ReestablishWindowImage
public import DCH.Merger.Machine.LostEqualityMaintain

/-! Recover the surviving physical rows and guard owners from the window
returned by the two archive passes. Only the middle's rows must be emitted. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open Historical FingerTree.Code
open scoped Classical
variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G

def rowEnds (endAt : Point→EndRow) (k : (Point ⊕ Point) × Option (Point × Point)) :=
  k.2.map (fun ab => (endAt ab.1,endAt ab.2))

theorem image_iff_keys {a b : Old} (ss : Sites table a b) (endAt : Point→EndRow) (xs : List SiteRow) :
    SiteImage (fun e => endAt e.point) ss xs ↔ xs.map SiteRow.ends=ss.rowKeys.map (rowEnds endAt) := by
  induction ss generalizing xs with
  | done a =>
    cases xs with
    | nil => exact ⟨fun _ => rfl,fun _ => .nil a⟩
    | cons v vs => constructor <;> intro h <;> cases h
  | step c t ih =>
    cases c with
    | forward p q r sound width =>
      cases xs with
      | nil => constructor <;> intro h <;> cases h
      | cons v vs =>
        constructor
        · intro h
          cases h with | forward _ empty _ _ _ tail =>
            exact congrArg₂ List.cons empty ((ih _).mp tail)
        · intro h
          obtain ⟨empty,tail⟩ := List.cons.inj h
          exact .forward v empty r sound width ((ih _).mpr tail)
    | reverse e f width neg =>
      cases xs with
      | nil => constructor <;> intro h <;> cases h
      | cons v vs =>
        constructor
        · intro h
          cases h with | reverse _ ends _ _ tail =>
            exact congrArg₂ List.cons ends ((ih _).mp tail)
        · intro h
          obtain ⟨ends,tail⟩ := List.cons.inj h
          exact SiteImage.reverse (row:=fun e : EdgeEquality S V G => endAt e.point) (e:=e) (f:=f) v ends width neg ((ih _).mpr tail)

theorem record_owner_keys {a b : Old} (ss : Sites table a b) :
    ss.records.map ownerKey=ss.rowKeys.map Prod.fst := by
  induction ss <;> simp_all [Sites.records,Sites.rowKeys]

variable {a b p q : SiteEnd S V G} {ss : Sites table a b} {part : ss.Local p q}
  {a' b' : SiteEnd S T G} {next : Sites table a' b'} {written : ℕ}

theorem guard_names (patch : ArchivePatch part next written) (guard : (Point ⊕ Point)→ℕ) :
    (a::patch.old.localPart.before.records).map (fun z => guard (ownerKey z))=
      (a'::patch.window.before.records).map (fun z => guard (ownerKey z)) ∧
    patch.old.localPart.after.records.map (fun z => guard (ownerKey z))=patch.window.after.records.map (fun z => guard (ownerKey z)) := by
  have pre := congrArg (List.map Prod.fst) patch.prefixKeys
  have post := congrArg (List.map Prod.fst) patch.suffixKeys
  rw [←record_owner_keys,←record_owner_keys] at pre post
  change (a::patch.old.front.records).map _=_ ∧ patch.old.back.records.map _=_
  have pf := congrArg (List.map guard) pre
  have sf := congrArg (List.map guard) post
  simp only [List.map_map,Function.comp_def] at pf sf
  exact ⟨congrArg₂ List.cons (congrArg guard patch.initial.symm) pf.symm,sf.symm⟩

/-- Private facing records may be replaced in the open interval. Its
boundary records are still available to the untouched exterior sites. -/
def updatedFaces (lo hi : ℝ) (old fresh : Point→EndRow) (p : Point) : EndRow :=
  if lo<p.1 ∧ p.1<hi then fresh p else old p

theorem wing_image {x y : Old} (s : Sites table x y) (left right : Point→EndRow)
    (held : ∀p, x.point.1≤p.1 → p.1≤y.point.1 → left p=right p) :
    s.rowKeys.map (rowEnds left)=s.rowKeys.map (rowEnds right) := by
  induction s with
  | done => rfl
  | @step a b c cell tail ih =>
    have same : rowEnds left (ownerKey b,cell.crossingKeys)=rowEnds right (ownerKey b,cell.crossingKeys) := by
      cases cell with
      | forward => rfl
      | reverse e f width neg =>
        change some (left e.point,left f.point)=some (right e.point,right f.point)
        rw [held e.point le_rfl (width.le.trans tail.order),held f.point width.le tail.order]
    exact congrArg₂ List.cons same (ih (fun p lo hi => held p (cell.width.le.trans lo) hi))

structure SharedWings (patch : ArchivePatch part next written) (left right : Point→EndRow) : Prop where
  before : patch.old.front.rowKeys.map (rowEnds left)=patch.old.front.rowKeys.map (rowEnds right)
  after_ : patch.old.back.rowKeys.map (rowEnds left)=patch.old.back.rowKeys.map (rowEnds right)

theorem shared_faces (patch : ArchivePatch part next written) (old fresh : Point→EndRow) :
    SharedWings patch old (updatedFaces patch.old.low.point.1 patch.old.high.point.1 old fresh) := by
  constructor
  · exact wing_image _ _ _ (fun p _ hi => by simp [updatedFaces,not_lt_of_ge hi])
  · exact wing_image _ _ _ (fun p lo _ => by simp [updatedFaces,not_lt_of_ge lo])

/-- The registry supplies the same endpoint record for a surviving exterior
crossing. All old incoming rows on that wing may then remain on the heap. -/
def reuse_window (patch : ArchivePatch part next written) (ends nextEnds : Point→EndRow) (wings : SharedWings patch ends nextEnds) {h P loc loc' room}
    (old : Window (fun e => ends e.point) patch.old.localPart h P loc room)
    (middle : List SiteRow) (built : SiteImage (fun e => nextEnds e.point) patch.window.live middle)
    (links : Segment h (rowHead old.after_) middle) (private_ : ∀v∈middle,v.Private P ∧ contents h loc' room v) :
    Window (fun e => nextEnds e.point) patch.window h P loc' room where
  before := old.before
  middle := middle
  after_ := old.after_
  first := (image_iff_keys _ nextEnds _).mpr <| patch.prefixKeys ▸ ((image_iff_keys _ ends _).mp old.first).trans wings.before
  changed := built
  last := (image_iff_keys _ nextEnds _).mpr <| patch.suffixKeys ▸ ((image_iff_keys _ ends _).mp old.last).trans wings.after_
  links := links
  private_ := private_

end DCH.Merger.Physical.PaperReplace.EqualityIndex
