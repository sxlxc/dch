module

public import DCH.Merger.ReestablishEnclosed
public import DCH.Merger.ReestablishPairPublication
public import DCH.Merger.RepairOutputBudget

/-! Locate the actual old and new intervals of a published archive. A row
outside the interval keeps its guard key and both crossing keys. -/

@[expose] public section
namespace DCH.Merger.Historical
open Overlay GuardIndex
variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "U" => discretize T G

structure ArchivePatch {a b p q : Old} {all : Sites table a b} (s : all.Local p q)
    {a' b' : New} (next : Sites table a' b') (written : ℕ) where
  old : Expanded s
  low : New
  high : New
  window : next.Local low high
  lowColumn : low.point.1=old.low.point.1
  highColumn : high.point.1=old.high.point.1
  lowOwner : ownerKey low=ownerKey old.low
  highOwner : ownerKey high=ownerKey old.high
  initial : ownerKey a'=ownerKey a
  prefixKeys : window.before.rowKeys=old.front.rowKeys
  suffixKeys : window.after.rowKeys=old.back.rowKeys
  prefixSlots : window.before.slots=old.front.slots
  suffixSlots : window.after.slots=old.back.slots
  count : window.live.records.length≤written+2

theorem stable_owner_of_column {v : SpliceView} (edit : v.Valid V T) (shrunk : upperClosure T⊆upperClosure V)
    (p : Old) (stable : StableEnd v p) (x : New) (column : x.point.1=p.point.1) : ownerKey x=ownerKey p := by
  have same : x=retype edit shrunk p stable := SiteEnd.column_injective
    (column.trans (congrArg Prod.fst (retype_point edit shrunk p stable)).symm)
  rw [same]
  cases p <;> rfl

theorem Sites.records_bands {p q : New} (s : Sites table p q) : s.records.length=s.bands.length := by
  induction s <;> simp_all [Sites.records,Sites.bands]

theorem Expanded.record_limit {a b p q : Old} {all : Sites table a b} {s : all.Local p q}
    (w : Expanded s) {x y : New} (mid : Sites table x y) {raw : List (SiteBand S T G)}
    {start : Updated T U G w.low} {u : Updated T U G p} {ue : Updated T U G q} {stop_ : Updated T U G w.high}
    (shape : mid.bands=SiteBand.fuse (w.left.bands start u++raw++w.right.bands ue stop_)) :
    mid.records.length≤raw.length+2 := by
  have one {i j : Old} (m : Margin i j) (a : Updated T U G i) (b : Updated T U G j) :
      (m.bands a b).length≤1 := by cases m <;> simp [Margin.bands]
  have small := SiteBand.fuse_length (w.left.bands start u++raw++w.right.bands ue stop_)
  rw [mid.records_bands,shape]
  simp only [List.length_append] at small
  have := one w.left start u
  have := one w.right ue stop_
  omega

end DCH.Merger.Historical
