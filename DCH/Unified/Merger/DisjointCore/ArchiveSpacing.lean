module
public import DCH.Unified.Merger.DisjointCore.Archive
public import DCH.Merger.ExchangeSpacing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open DCH.Merger Overlay Historical Exchange GuardIndex PerturbCmp Set
open scoped Classical

variable {S T : Finset Point} {G K : Finset Shortcut} {t : Params}
  {tab : CandidateTable S} {ss : List SiteData} {e f : EdgeEquality S T G}
  {i j : EdgeEquality T S K}

theorem names_origins {rs : List (Record tab T G)}
    (rows : List.Forall₂ (fun r z => z.lo.matches t false r.lo) rs ss) :
    (names rs).image PointCertificate.origin = archiveOrigins t ss := by
  induction rows with
  | nil => simp [names,archiveOrigins]
  | @cons r z rs ss hit _ ih =>
    change (names ([r] ++ rs)).image PointCertificate.origin = _
    rw [names_append,Finset.image_union,ih]
    obtain ⟨lo,hi,cell⟩ := r
    cases lo with
    | equality a =>
      obtain ⟨kind,_⟩ := hit
      simp [names,SiteEnd.names,archiveOrigins,kind]
    | selected c =>
      obtain ⟨kind,origin,_⟩ := hit
      simp [names,SiteEnd.names,archiveOrigins,kind,origin]

theorem all_crossings (strip : Strip e f i j)
    (range : ∀ z : EdgeEquality S T G, z.point.1 ∈ Icc e.point.1 f.point.1)
    (s : Sites tab (.equality e) (.equality f)) :
    ∀ z : EdgeEquality S T G, z.point ∈ s.equalities.image EdgeEquality.point :=
  fun z => (s.front_index strip.forward strip.width strip.gp strip.dis strip.front
    strip.domains (range z)).mpr ⟨z.front,(front_unchanged strip.front z.inner).mp z.facing⟩

theorem ArchiveSpacing.on_sites (spacing : ArchiveSpacing t S T G ss)
    (strip : Strip e f i j)
    (range : ∀ z : EdgeEquality S T G, z.point.1 ∈ Icc e.point.1 f.point.1)
    (s : Sites tab (.equality e) (.equality f))
    (origins : s.certs.image PointCertificate.origin = archiveOrigins t ss) :
    SpliceView.SpacedOn T G (fields s.certs s.equalities) (forwardZone S T G) := by
  obtain ⟨Q,X,selected,all_,gap⟩ := spacing
  have inj : Function.Injective (PointCertificate.origin (S:=S) (T:=T) (H:=G)) := by
    intro c d eq
    exact SiteEnd.selected.inj (SiteEnd.column_injective
      (a₁:=.selected c) (a₂:=.selected d) (congrArg Prod.fst eq))
  have same : s.certs = Q := Finset.image_injective inj (origins.trans selected.symm)
  have eq : s.equalities.image EdgeEquality.point = X.image EdgeEquality.point := by
    apply Finset.Subset.antisymm
    · exact Finset.image_subset_iff.mpr fun z _ => all_ z
    exact Finset.image_subset_iff.mpr fun z _ => all_crossings strip range s z
  rw [fields,same,eq]
  exact gap

end DCH.Unified.Merger.DisjointCore
