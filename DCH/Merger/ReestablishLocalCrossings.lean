module

public import DCH.Merger.ReestablishWindowImage
public import DCH.Merger.CertificateColumns

/-! The incoming guard of a site gives an ordered, duplicate-free crossing
stream directly from the historical records. Reading the initial guard
once accounts for a crossing at the left boundary. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex CertificateEventDelta
open scoped Classical
variable {S T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S T G

def crossingOf : (Point ⊕ Point)→Option Point
  | .inl _ => none
  | .inr p => some p

theorem Cell.archive_handles {a b : End} (cell : Cell table a b) :
    cell.band.handles=siteContact a++siteContact b := by
  cases cell with
  | forward a b archive sound width => cases a <;> cases b <;> rfl
  | reverse => rfl

private theorem Sites.with_first {a b : End} (s : Sites table a b) :
    (siteContact a++s.bands.flatMap SiteBand.handles).toFinset=((a::s.records).flatMap siteContact).toFinset := by
  induction s with
  | done => simp [Sites.bands,Sites.records]
  | @step a b c cell tail ih =>
    have more := congrArg (fun keys => (siteContact a).toFinset∪keys) ih
    simpa only [Sites.bands,List.flatMap_cons,Sites.records,List.toFinset_append,cell.archive_handles,
      Finset.union_assoc,Finset.union_left_idem] using more

theorem Sites.all_handles {a b : End} (s : Sites table a b) (width : a.point.1<b.point.1) :
    (s.bands.flatMap SiteBand.handles).toFinset=((a::s.records).flatMap siteContact).toFinset := by
  cases s with
  | done => exact (lt_irrefl _ width).elim
  | step cell tail =>
    simp only [Sites.bands,List.flatMap_cons,Sites.records,List.toFinset_append,cell.archive_handles,Finset.union_assoc]
    have rest := tail.with_first
    simp only [List.toFinset_append,List.flatMap_cons] at rest
    rw [rest]

def crossingPoints {a b : End} (s : Sites table a b) :=
  (a::s.records).filterMap (fun e => crossingOf (ownerKey e))

theorem Sites.crossing_columns {a b : End} (s : Sites table a b) (width : a.point.1<b.point.1) (x : ℝ) :
    x∈(crossingPoints s).map Prod.fst ↔ x∈columns s.bands := by
  have proj : (fun z : End => (siteContact z).map (fun e => e.point))=
      (fun z : End => (crossingOf (ownerKey z)).toList) := by funext z;cases z <;> rfl
  have pts : ((a::s.records).flatMap siteContact).map (fun e => e.point)=crossingPoints s := by
    rw [List.map_flatMap]
    simp [proj,crossingPoints,List.filterMap_eq_flatMap_toList]
  have hs : ∀e, e∈s.bands.flatMap SiteBand.handles ↔ e∈(a::s.records).flatMap siteContact :=
    fun e => by rw [←List.mem_toFinset, s.all_handles width,List.mem_toFinset]
  simp only [←pts,List.mem_map,columns,hs]
  aesop

theorem Sites.crossing_order {a b : End} (s : Sites table a b) :
    (crossingPoints s).Pairwise (fun x y => x.1<y.1) := by
  have ordered : (a::s.records).Pairwise (fun x y => x.point.1<y.point.1) := by
    induction s with
    | done => exact List.pairwise_singleton _ _
    | @step a b c cell tail ih =>
      refine List.Pairwise.cons (fun z m => ?_) ih
      rcases List.mem_cons.mp m with rfl|later
      · exact cell.width
      · exact cell.width.trans ((List.pairwise_cons.mp ih).1 z later)
  apply List.pairwise_filterMap.mpr (ordered.imp ?_)
  intro p q h x xp y yq
  cases p <;> cases q <;> simp_all [ownerKey,crossingOf,SiteEnd.point]

end DCH.Merger.Historical
