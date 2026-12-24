module

public import DCH.Merger.Machine.LostEqualityCopySites

/-! Both local scans preserve the geometric order modulo the sign used by
the scratch comparison. Fresh comparison records remain disjoint from
all source shells and public equality records. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open Historical PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish
open BridgeCode.CertificateDifference (Ordered addresses)
open scoped Classical

theorem right_columns {S T G} {table : CandidateTable S} {a b : SiteEnd S T G} (ss : Sites table a b)
    (ends : Point→EndRow) (columns : ∀p,(ends p).column=p.1) :
    (((ss.records.map ownerKey).filterMap (eventValue ends)).map Prod.snd).Pairwise (·<·) := by
  have trueOrder := ss.crossing_order
  have suffix : (ss.records.filterMap (fun z => crossingOf (ownerKey z))).Pairwise (fun x y => x.1<y.1) := by
    cases h : crossingOf (ownerKey a) <;> simp [crossingPoints,h] at trueOrder
    · exact trueOrder
    · exact trueOrder.2
  have eq (zs : List (SiteEnd S T G)) :
      (((zs.map ownerKey).filterMap (eventValue ends)).map Prod.snd) =
        (zs.filterMap (fun z => crossingOf (ownerKey z))).map Prod.fst := by
    induction zs with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.map_cons,List.filterMap_cons,List.map_cons]
      cases e : crossingOf (ownerKey x) <;> simp only [eventValue,e,Option.map_none,Option.map_some, List.map_cons,columns,ih]
  rw [eq]
  exact List.pairwise_map.mpr suffix

theorem comparison_order (xs : List ComparisonRow) (issued : List (ℕ×ℝ))
    (values : xs.map ComparisonRow.source=issued.reverse) (order : (issued.map Prod.snd).Pairwise (·<·)) :
    Ordered (xs.map ComparisonRow.key) := by
  have sorted : (xs.map ComparisonRow.source).Pairwise (fun p q => q.2<p.2) := by
    rw [values,List.pairwise_reverse]
    exact List.pairwise_map.mp order
  apply List.pairwise_map.mpr ((List.pairwise_map.mp sorted).imp ?_)
  intro a b lt
  exact neg_le_neg (le_of_lt lt)

theorem Marks.copied {h P ends ks vs} (marks : Marks h P ends ks vs) {rs : List ComparisonRow}
    (values : rs.map ComparisonRow.source=(ks.filterMap (eventValue ends)).reverse) (r : ComparisonRow) (m : r∈rs) :
    r.publicId∉P ∧ CertificateDifference.Column h r.source ∧ RefAt h r.publicId := by
  have occurs := List.mem_reverse.mp (values ▸ List.mem_map_of_mem (f:=ComparisonRow.source) m)
  obtain ⟨k,mem,hit⟩ := List.mem_filterMap.mp occurs
  have find {ks vs} (marks : Marks h P ends ks vs) (key) (ink : key∈ks) : ∃v,Mark h P ends key v := by
    induction marks with
    | nil => cases ink
    | cons marker _ ih =>
      rcases List.mem_cons.mp ink with rfl|further
      · exact ⟨_,marker⟩
      · exact ih further
  obtain ⟨v,marker⟩ := find marks k mem
  cases seen : crossingOf k with
  | none => simp [eventValue,seen] at hit
  | some p =>
    have eq : ((ends p).addr,(ends p).column)=r.source := Option.some.inj (by simpa [eventValue,seen] using hit)
    have mem : p∈crossingOf k := by simp [seen]
    have data := marker.crossing p mem
    have id : (ends p).addr=r.publicId := congrArg Prod.fst eq
    exact ⟨id ▸ data.1,eq ▸ data.2,id ▸ marker.next p mem⟩

theorem ComparisonRows.distinct {base h : Storage} (xs : List ComparisonRow)
    (al : Allocated base h (xs.map ComparisonRow.addr)) : (addresses (xs.map ComparisonRow.key)).Nodup := by
  simpa [addresses,List.map_map,Function.comp_def,ComparisonRow.key] using al.nodup

theorem ComparisonRows.read_head (xs : List ComparisonRow) : comparisonHead xs=Incidence.head (xs.map ComparisonRow.key) := by
  cases xs <;> rfl

end DCH.Merger.Physical.PaperReplace.EqualityIndex
