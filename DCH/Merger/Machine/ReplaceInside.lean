module

public import DCH.Merger.Machine.ReplaceBlankCall

/-! The entry test is exhaustive. For both input directions the final state again gives a complete representation for the selected direction. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs ClipAccess Stations
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {ports front : SourceFace.Slots}
local notation "BlankAt" => SourceFace.Blank (SplicePost.view (Opened.post x)) V T (Slab.G u) (Slab.ranges u) lo hi

variable {store : CutStore} {fixed tags : Point → EdgeNames} {idx : Seeds} {data : GuideFields}
  {img : SourceImage (I.replace d p L)}
local notation "before_" => IndexedArchive.Guarded (d:=d) (Slab.archive u edge) store s (Slab.start u)
  (Slab.selected u) tags fixed ports front (Slab.sta u) idx (Slab.book u) data
local notation "Back" edit:max => Opposite (K:=Slab.K u) (Opened.next x)
  (Sites.bands (SourceFace.Blank.sites edit (Slab.whole u)))
local notation "Home" edit:max => Housed img d (SourceFace.Blank.sites edit (Slab.whole u))
  (Slab.start u) (Slab.rows u) (Slab.selected u) (Slab.owners u) (Slab.faces u)

namespace Cabinet
variable {X : Finset Point} {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}

/-- Replacing an exposed interior point that disappears, with a supplied base policy.
Both constructor proofs include the timed read of the neighboring clipped-edge slots. -/
theorem Valid.replace_inside (ok : f.Valid) (legal : LegalReplace I d p L)
    (gone : p∉(J).points) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (inside : f.Interior p lo hi)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf f.image.A f.image.B).owns I q i)
    (large : 125≤csp) :
    ∃out,Branch I d p L (f.locateAt p) lo hi reuse csp f out ∧ Finished f p L csp out := by
  by_cases contact : f.Contact lo hi
  · obtain ⟨out,exec,ret⟩ := ok.replace_contact legal gone gp gp' ex ex' inside contact policy large
    exact ⟨out,.contact exec,ret.finish⟩
  · exact ok.replace_blank legal gone gp gp' ex ex' inside contact policy csp

theorem Valid.replace_interior (ok : f.Valid) (legal : LegalReplace I d p L)
    (gone : p∉(J).points) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (inside : f.Interior p lo hi) :
    ∃out,Branch I d p L (f.locateAt p) lo hi (fun _ => none) 125 f out ∧ Finished f p L 125 out :=
  ok.replace_inside legal gone gp gp' ex ex' inside (fun _ _ _ impossible => nomatch impossible) le_rfl

end Cabinet

end DCH.Merger.Physical.PaperReplace
