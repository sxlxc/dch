module

public import DCH.Merger.GuardLandingWings
public import DCH.Merger.GuardLandingSplit
public import DCH.Merger.CreateMarkerArchives
public import DCH.Merger.CreateRetainSite
public import DCH.Merger.GuardLanding
public import DCH.Merger.Machine.StationLabelWings
import Mathlib.Tactic

/-! Merge the freshly planted pointers with those on the untouched wings, then transfer the entire station line across Create Shortcuts. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Historical GuardIndex Cslib.Algorithms.Lean
open scoped Classical


namespace Stations

variable {book out : StationStore} {i j k : ℕ}

open Overlay
variable {S T V : Finset Point} {G H : Finset Shortcut} {tab : CandidateTable S}
  {a b c : SiteEnd S T G} {site : Sites tab a b} {v : StationSeed}
  {x y : SiteKey} {ks : List SiteKey}

variable {p q r : SiteEnd S T G} {part : site.Local p q} {n : Names}
  {g : Bool} {h : ℝ} {fuel : ℕ} {es : List (SiteEnd S T G)}
local notation "End" => SiteEnd S T G

variable {data : Exits}
local notation "holds" => StationLine book (Names.atSite n) (Names.port n)

open Set
variable {pins : Point → ℕ} {ps : List Point} {rows : List MarkerRead.Row}

variable {ms : List StationMark} {cur : StationMark} {z : Point}

variable {f j' e : SiteEnd S V H} {prev : Sites tab f j'} {n' : Names}
  {old now : GuideFields}

variable {aa bb first stop : SiteEnd S V G}
  {base : Sites tab aa bb} {piece : base.Local first stop}
  {len : ℕ} {patch : ArchivePatch piece site len}
  {K : Finset Shortcut} {oldTab : CandidateTable V}
  {prior : Opposite (K:=K) oldTab base.bands} {l r' : Point} {view : SpliceView}
local notation "fringe_" => FringeInput piece prior view l r' T

variable {aa' bb' : SiteEnd S T H} {result : Sites tab aa' bb'}
local notation "closed_" => Icc (Prod.fst (SiteEnd.point first)) (Prod.fst (SiteEnd.point stop))
local notation "front_" => SameMarks n n' (Expanded.front (ArchivePatch.old patch)) (Sites.Local.before (ArchivePatch.window patch))
local notation "back_" => SameMarks n n' (Expanded.back (ArchivePatch.old patch)) (Sites.Local.after (ArchivePatch.window patch))

structure Band (ps : List Point) (lo hi : ℝ) (T : Finset Point) (H : Finset Shortcut) : Prop where
  order : sortedView ps
  mem : ∀z,z∈ps ↔ z∈ClippedChain T H ∧ z.1∈Icc lo hi

theorem band_extent (patch : ArchivePatch piece site len) (x : ℝ)
    (m : x∈closed_) : x∈Icc patch.low.point.1 patch.high.point.1 := by
  rw [patch.lowColumn,patch.highColumn]
  exact ⟨(patch.old.left.sites tab).order.trans m.1,m.2.trans (patch.old.right.sites tab).order⟩

theorem Refreshed.pin_outside (fr : fringe_) (br : patch.Brackets l r')
    (pinned : Pinned base n old.pins) (front : front_) (back : back_)
    (run : Refreshed n' patch.window.live old now ps)
    (u : Point) (bounds : u.1∈Icc a.point.1 b.point.1) (missing : u∉ps)
    (earlier : u∈ClippedChain T G) (live : u∈ClippedChain T H) (zone : u.1∈forwardZone S T H)
    (col : u.1∉closed_) :
    ∃z,site.Landing u.1 z ∧ now.pins u=n'.atSite z := by
  obtain ⟨was,inside,off⟩ := fr.pin_frame br earlier live zone col
  rw [front.bounds.1,back.bounds.2] at bounds
  obtain ⟨e,land,ptr⟩ := pinned _ was bounds inside
  rw [run.held u missing,ptr]
  rcases off with l|r
  · have left := (patch.old.localPart.before_landing l).mp land
    obtain ⟨z,h,eq⟩ := front.pin left
    exact ⟨z,(patch.window.before_landing (l.trans_eq patch.lowColumn.symm)).mpr h,eq.symm⟩
  · have right := (patch.old.localPart.after_landing r).mp land
    obtain ⟨z,h,eq⟩ := back.pin right
    exact ⟨z,(patch.window.after_landing (patch.highColumn.trans_le r)).mpr h,eq.symm⟩

theorem Refreshed.pin_join (fr : fringe_) (br : patch.Brackets l r')
    (pinned : Pinned base n old.pins) (front : front_) (back : back_)
    (run : Refreshed n' patch.window.live old now ps)
    (change : Band ps first.point.1 stop.point.1 T H)
    (outside : ∀p : Point,p.1∉closed_ → p∈ClippedChain T H → p∈ClippedChain T G)
    (same : SameMarks n' n' site result) : Pinned result n' now.pins := by
  intro u live bounds zone
  rw [same.bounds.1,same.bounds.2] at bounds
  have local_ : ∃z,site.Landing u.1 z ∧ now.pins u=n'.atSite z := by
    by_cases col : u.1∈closed_
    · obtain ⟨e,land,ptr⟩ := run.links u ((change.mem _).mpr ⟨live,col⟩)
      exact ⟨e,(patch.window.landing (band_extent patch _ col)).mpr land,ptr⟩
    · exact run.pin_outside fr br pinned front back u bounds (fun m => col ((change.mem _).mp m).2)
        (outside _ col live) live zone col
  obtain ⟨z,h,ptr⟩ := local_
  obtain ⟨w,ready,held⟩ := same.pin h
  exact ⟨w,ready,ptr.trans held.symm⟩

theorem Refreshed.exit_join (front : front_) (back : back_)
    (lab : old.exits.Valid n base) (run : Refreshed n' patch.window.live old now ps)
    (same : SameMarks n' n' site result) (line : StationLine book n'.atSite n'.port result) :
    now.exits.Valid n' result := by
  obtain ⟨before,after⟩ := exit_split lab patch.old.localPart
  exact same.labels (run.assembled (same.line line) patch.window (front.labels before) (back.labels after))

end Stations

end DCH.Merger.Physical.PaperReplace
