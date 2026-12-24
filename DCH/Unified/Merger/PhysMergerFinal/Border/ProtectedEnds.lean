module
public import DCH.Unified.Merger.PhysMergerFinal.Border.RetainedCuts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {name : Name}
  {side flip : Bool} {pt : Point} {xs : List Point} {old f : Heap} {src out : Start.Memory}
  {job : Work root I J K G name side flip pt xs old f src out}
open Launch (edited oldInner)

open Set
variable {u w lo hi : Loc} {g : Heap} {l d : BoundRec} {vs : List Loc}
  {handle : Word} {phi n : ℕ} {ys : List SiteData} {o : Forward.Memory}


open Historical Exchange
variable {V : Finset Point} {view : SpliceView} {left right : Point}
  {oldP oldQ : SiteEnd S V H} {ss : List SiteData}
local notation "Prior" => SiteEnd S V H


open GuardIndex ArchiveWindow
variable {oldA oldB : SiteEnd S V H} {all : Historical.Sites tab oldA oldB}
  {part : all.Local oldP oldQ}
  {R : Finset Shortcut} {oldTab : CandidateTable V}
  {prior : Opposite (K:=R) oldTab all.bands}
  {sites : Historical.Sites tab p q} {written : ℕ}
  {prefix_ middle suffix_ : List SiteData}


open Historical.ReverseWing
variable {a b : SiteEnd V S R} {i j : SiteEnd T S R} {dir : Bool}
  {rows : CandidateTable T}
local notation "away" => ReverseWing.Before (l:=left) (r:=right) (d:=dir)
local notation "Ar" => HeldSegment S R oldTab
local notation "Br" => HeldSegment S R rows

open Seeding
variable {pre post mid was : List (HeldSegment S R oldTab)}
  {head tail core whole : List (HeldSegment S R rows)}
  {bands : List (SiteBand S T H)} {us : List SiteData}

variable {N L : Finset Shortcut} {E : Finset Point}
  {e f : EdgeEquality S T H} {u v : EdgeEquality T S R}

structure ProtectedEnds (τ : Params) (S T : Finset Point) (H N : Finset Shortcut)
    (ss : List SiteData) : Prop where
  active : ∀ k ∈ N, k.effective T ∧ k.Local (upperClosure S) (upperClosure T)
  apart : (N : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))
  exits : ∀ c : PointCertificate S T H, c.origin ∈ archiveOrigins τ ss →
    c.left ∈ frontier (clippedRegion (upperClosure T) N) ∧
    c.right ∈ frontier (clippedRegion (upperClosure T) N)

theorem pair_origins (pair : History.Pair τ S T H R ss us) :
    pair.archive.certs.image PointCertificate.origin = archiveOrigins τ ss := by
  rw [←names_inside]
  simp only [SiteEnd.names,List.toFinset_nil,Finset.union_empty]
  exact names_origins (pair.ordinary.imp fun _ _ h => h.low)

theorem protect (pair : History.Pair τ S T H R ss us) (next : ProtectedEnds τ S T H N ss) :
    Historical.Preserves S T H N pair.archive.markerSet := by
  refine ⟨pair.strip.front,next.active,next.apart,?_⟩
  intro z hz _
  rw [Historical.Sites.marker_fields,GuardIndex.fields,MarkerGap.selectedMarkers] at hz
  have exits := next.exits
  rw [←pair_origins pair] at exits
  rcases Finset.mem_union.mp hz with hits|hit
  · rcases Finset.mem_union.mp hits with hit|hit
    · obtain ⟨c,m,rfl⟩ := Finset.mem_image.mp hit
      exact (exits c (Finset.mem_image_of_mem _ m)).1
    obtain ⟨c,m,rfl⟩ := Finset.mem_image.mp hit
    exact (exits c (Finset.mem_image_of_mem _ m)).2
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hit
  exact (front_unchanged (fun k m => (next.active k m).2) e.inner).mpr
    ((front_unchanged pair.strip.front e.inner).mp e.facing)

theorem retiled {A B : List Point} (a : A = UpperChain A.toFinset) (b : B = UpperChain B.toFinset)
    (pair : History.Pair τ A.toFinset B.toFinset H R ss us)
    (one : ProtectedEnds τ A.toFinset B.toFinset H N ss)
    (two : ProtectedEnds τ B.toFinset A.toFinset R L us) :
    Certified τ A B N ss ∧ Certified τ B A L us := by
  obtain ⟨changed⟩ := renewed pair (protect pair one) (Finset.Subset.refl _)
  obtain ⟨other,_⟩ := rotated changed
  obtain ⟨done⟩ := renewed other (protect other two) (Finset.Subset.refl _)
  exact (pair_history b a done).symm

theorem regular_direction (pair : History.Pair τ S T H R ss us)
    (next : ProtectedEnds τ S T H N ss)
    (density : SpliceView.SpacedOn T N pair.archive.markerSet (forwardZone S T N)) :
    ArchiveSpacing τ S T N ss := by
  let keep := protect pair next
  let arch := keep.sites pair.archive (Finset.Subset.refl _)
  have valid : Strip (keep.equality pair.e) (keep.equality pair.f) pair.i pair.j :=
    ⟨⟨pair.strip.gp,pair.strip.dis,keep.cuts,pair.strip.back⟩,
      pair.strip.lo,pair.strip.hi,pair.strip.width⟩
  refine ⟨arch.certs,arch.equalities,?_,all_crossings valid
    (fun z => pair.range (keep.original z)) arch,?_⟩
  · rw [←names_inside]
    change (names (Exchange.inside arch) ∪ (SiteEnd.equality (keep.equality pair.f)).names.toFinset).image
      PointCertificate.origin = _
    simp only [SiteEnd.names,List.toFinset_nil,Finset.union_empty]
    exact names_origins ((cut_forward keep _ _ pair.ordinary).imp fun _ _ hit => hit.low)
  rw [←Historical.Sites.marker_fields,keep.all_marks]
  exact density

end DCH.Unified.Merger.PhysMergerFinal.Border
