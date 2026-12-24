module
public import DCH.Unified.Merger.PhysMergerFinal.ContactBand.Hit
import Mathlib.Tactic

/-! After the first equality, replace just the inverted endpoint. The
residual interval may have zero width when the far bound was hit. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.ContactBand
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open Set OracleArray TreeSplitter Contact

variable {S V T U : Finset Point} {H K : Finset Shortcut} {back : Bool}
  {a b : InitialEnd S T U H} {e : EdgeEquality S T H} {F : List (SiteBand S T H)}


def west (back : Bool) (a : InitialEnd S T U H) (e : EdgeEquality S T H) :=
  if back then a else InitialEnd.fixed (.equality e)

def east (back : Bool) (b : InitialEnd S T U H) (e : EdgeEquality S T H) :=
  if back then InitialEnd.fixed (.equality e) else b

def piece (back : Bool) (a b : InitialEnd S T U H) (e : EdgeEquality S T H) : SiteBand S T H :=
  if back then .reversed (.equality e) (.cut b.point.1)
  else .reversed (.cut a.point.1) (.equality e)

def attach (back : Bool) (a b : InitialEnd S T U H) (e : EdgeEquality S T H)
    (F : List (SiteBand S T H)) :=
  if back then F ++ [piece back a b e] else piece back a b e :: F

def trim (back : Bool) (e : EdgeEquality S T H) (s : Slice (SiteInput S)) :=
  (trimSlice (if back then .high else .low) e.point.1 s).1

def reduce (back : Bool) (e : EdgeEquality S T H) (s : TreeSplitter.Open ℝ) :=
  (trimSplitter (if back then .high else .low) e.point.1 s).1

theorem handles : (piece back a b e).handles = [e] := by cases back <;> rfl

theorem Hit.order (hit : Hit back a b e) :
    (west back a e).point.1 ≤ (east back b e).point.1 := by
  cases back
  · exact hit.range.2
  exact hit.range.1

theorem Hit.compatible (hit : Hit back a b e) :
    (west back a e).Compatible (east back b e) := by
  cases back
  · exact InitialEnd.left_eq_compatible _ _ hit.range.2
  exact InitialEnd.right_eq_compatible _ _ hit.range.1

theorem Hit.restrict (hit : Hit back a b e) :
    RoofSite S T U H (west back a e).point.1 (east back b e).point.1 := by
  cases back
  · exact hit.model.restrict hit.range.1.le le_rfl
  exact hit.model.restrict le_rfl hit.range.2.le

theorem Hit.sound (hit : Hit back a b e) : (piece back a b e).Sound U := by
  cases back
  · exact ⟨hit.strict _ ⟨le_rfl,hit.range.1⟩,trivial,fun _ hx => hit.strict _ ⟨hx.1.le,hx.2⟩⟩
  exact ⟨trivial,hit.strict _ ⟨hit.range.2,le_rfl⟩,fun _ hx => hit.strict _ ⟨hx.1,hx.2.le⟩⟩

theorem Hit.attach_tiles (hit : Hit back a b e)
    (rest : SiteBand.Tiling U (west back a e).point.1 (east back b e).point.1 F) :
    SiteBand.Tiling U a.point.1 b.point.1 (attach back a b e F) := by
  cases back
  · exact .cons _ hit.sound hit.range.1 rest
  exact rest.append (.cons _ hit.sound hit.range.2 (.nil _))

variable {s : Slice (SiteInput S)} {tree : TreeSplitter.Open ℝ}
  {read : ℝ → SiteInput S} {W : EdgeWindows S U}

theorem Hit.trim_rows (hit : Hit back a b e) (rows : SliceRows a.point b.point s) :
    SliceRows (west back a e).point (east back b e).point (trim back e s) := by
  cases back
  · exact rows.trimLow e.point hit.range.1.le
  exact rows.trimHigh e.point hit.range.2.le

theorem Hit.reduce_rows (hit : Hit back a b e) (rows : SiteRows read a.point b.point tree.items) :
    SiteRows read (west back a e).point (east back b e).point (reduce back e tree).items := by
  cases back
  · exact rows.trimLeft e.point hit.range.1.le
  exact rows.trimRight e.point hit.range.2.le

theorem Hit.payload (hit : Hit back a b e)
    (rest : PayloadInitial W (west back a e) (east back b e) (trim back e s) F) :
    PayloadInitial W a b s (attach back a b e F) := by
  cases back
  · cases a with
    | fixed => have := hit.lost;contradiction
    | inverted => exact .prefix _ _ e (hit.first W) hit.range hit.strict rest
  cases b with
  | fixed => have := hit.lost;contradiction
  | inverted => exact .suffix _ _ e (hit.first W) hit.range hit.strict rest

theorem Hit.initial (hit : Hit back a b e)
    (rest : InitialRun W read (west back a e) (east back b e) (reduce back e tree) F) :
    InitialRun W read a b tree (attach back a b e F) := by
  cases back
  · cases a with
    | fixed => have := hit.lost;contradiction
    | inverted => exact .prefix _ _ e (hit.first W) hit.range hit.strict rest
  cases b with
  | fixed => have := hit.lost;contradiction
  | inverted => exact .suffix _ _ e (hit.first W) hit.range hit.strict rest

theorem Hit.collapsed (hit : Hit back a b e)
    (far : e.point.1 = (if back then a else b).point.1) :
    (west back a e).point.1 = (east back b e).point.1 := by
  cases back
  · exact far
  exact far.symm

theorem Hit.only (hit : Hit back a b e) (far : e.point.1 = (if back then a else b).point.1) :
    InitialRun W read a b tree [piece back a b e] ∧ PayloadInitial W a b s [piece back a b e] := by
  have zero : attach back a b e [] = [piece back a b e] := by cases back <;> rfl
  rw [←zero]
  exact ⟨hit.initial (.collapsed (hit.collapsed far)),hit.payload (.collapsed (hit.collapsed far))⟩

theorem Hit.complete (hit : Hit back a b e) (W : EdgeWindows S U)
    (rows : SliceRows a.point b.point s) :
    ∃ F, PayloadInitial W (west back a e) (east back b e) (trim back e s) F ∧
      PayloadInitial W a b s (attach back a b e F) ∧ SiteBand.Tiling U a.point.1 b.point.1
        (attach back a b e F) := by
  obtain ⟨F,ok⟩ := repairPayloadInitial W _ _ _ (hit.trim_rows rows) hit.order
    hit.compatible hit.restrict
  exact ⟨F,ok,hit.payload ok,(hit.payload ok).certificate hit.model⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.ContactBand
