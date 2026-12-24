module

public import DCH.Merger.Machine.ReplaceStepCost

/-! Replace on the interior region of a stored pair of chains. A retained pivot requires no neighborhood assumption. The splice receives the user's locator and the measured packet. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {X : Finset Point}

namespace Cabinet
variable {f : Cabinet I d X}

/-- The coverage condition is needed only when the coordinate disappears. -/
def InRange (f : Cabinet I d X) (p : Point) (L : List Point) :=
  p∉L → ∃lo hi,f.Interior p lo hi

theorem Valid.step (ok : f.Valid) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (range : f.InRange p L)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf f.image.A f.image.B).owns I q i)
    (large : 125≤csp) :
    ∃out : CallResult (Cabinet (J) d X),Step f (f.locateAt p) L reuse csp out ∧ Post f L csp out := by
  have test := ok.test legal
  by_cases keep : p∈L
  · have unchanged : (J)=I :=
      (congrArg (I.replace d p) (Solo.retain_one ok.legal legal keep)).trans (Retained.unchanged I d p)
    rw [unchanged]
    exact ⟨_,.keep (by simpa only [keep,decide_true] using test),ok.keep_post gp ex _ _ _⟩
  obtain ⟨lo,hi,inside⟩ := range keep
  have gone := absent_pivot ok.legal legal ex keep
  obtain ⟨out,branch,ret⟩ := ok.replace_inside legal gone gp gp' ex ex' inside policy large
  have read := ok.read p (upperVertices_subset _ (mem_upperChain.mp legal.exposed))
  exact ⟨_,.splice read (by simpa only [keep,decide_false] using test)
    (Metered.entry_spec _ _ _ _ _).1 branch,ret.install _ _⟩

theorem Valid.replace (ok : f.Valid) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (range : f.InRange p L) :
    ∃out : CallResult (Cabinet (J) d X),
      Step f (f.locateAt p) L (fun _ => none) 125 out ∧ Post f L 125 out :=
  ok.step legal gp gp' ex ex' range (fun _ _ _ impossible => nomatch impossible) le_rfl

end Cabinet

end DCH.Merger.Physical.PaperReplace
