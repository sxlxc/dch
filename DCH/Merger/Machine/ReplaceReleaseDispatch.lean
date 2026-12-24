module

public import DCH.Merger.Machine.ReplaceReleaseReturn

/-! Both branches have the same allowance, including a blank edit that changes only the source, incident bridges and shortcuts. -/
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


namespace Reclaim
variable {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}
  {index : FieldsAt} {tr : Cabinet.Trace f₀ p L} {silent : Cabinet.BlankTrace f₀ p L lo hi}
  {lost : List Row} {issued : List Bundle}

variable {w : Depot I d X} {Y : Inputs} {out : CallResult (Cabinet Y d X)}

theorem dispatch {result : CallResult (Cabinet (I.replace d p L) d X)}
    (old : Ready f index) (run : Cabinet.Branch I d p L handle lo hi reuse csp f result)
    (valid : result.state.Valid) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf f.image.A f.image.B).owns I q i) :
    ∃lost issued,Schedule I d p L handle reuse csp f result lost issued ∧
      Allow f index L csp result.state result.output.length lost issued := by
  cases run with
  | contact action =>
    cases action with
    | contact t actual =>
      obtain ⟨lost,issued,cap,done_,bound⟩ := contact_cleanup old actual valid legal gone gp gp' ex ex' policy
      exact ⟨lost,issued,.contact t actual cap,contact_budget actual done_ bound⟩
  | blank t actual =>
    have closed := blank_cleanup old actual valid legal gp gp' ex ex'
    exact ⟨[],[],.blank t actual,empty_budget closed (quiet_reserve actual legal csp)⟩

theorem Depot.Valid.replace_using (ok : w.Valid) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (range : w.cabinet.InRange p L)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf w.cabinet.image.A w.cabinet.image.B).owns I q i)
    (large : 125≤csp) :
    ∃ret : CallResult (Depot (J) d X),
      Run w (w.loc.locate p) L reuse csp ret ∧ Return w L csp ret := by
  have test : (w.cabinet.test (w.loc.locate p) L).ret=decide (p∈L) := ok.valid.test legal
  by_cases keep : p∈L
  · have unchanged : (J)=I :=
      (congrArg (I.replace d p) (Solo.retain_one ok.valid.legal legal keep)).trans (Retained.unchanged I d p)
    rw [unchanged]
    have base := ok.valid.keep_post gp ex (w.loc.locate p) L csp
    exact ⟨_,.keep (by simpa only [keep,decide_true] using test),finish base
      (empty_budget (nothing ok) (Nat.le_add_right _ _)) gp ex⟩
  obtain ⟨lo,hi,inside⟩ := range keep
  have gone := absent_pivot ok.valid.legal legal ex keep
  obtain ⟨result,branch,ret⟩ := ok.valid.replace_inside legal gone gp gp' ex ex' inside policy large
  obtain ⟨lost,issued,scheduled,allow⟩ := dispatch ok branch ret.valid legal gone gp gp' ex ex' policy
  have read := ok.valid.read p (upperVertices_subset _ (mem_upperChain.mp legal.exposed))
  exact ⟨_,.replace read (by simpa only [keep,decide_false] using test)
    (Metered.entry_spec _ _ _ _ _).1 scheduled,finish (ret.install _ _) allow gp' ex'⟩

theorem Depot.Valid.replace (ok : w.Valid) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (range : w.cabinet.InRange p L) :
    ∃ret : CallResult (Depot (J) d X),
      Run w (w.loc.locate p) L (fun _ => none) 125 ret ∧ Return w L 125 ret :=
  ok.replace_using legal gp gp' ex ex' range (fun _ _ _ impossible => nomatch impossible) le_rfl

end Reclaim

end DCH.Merger.Physical.PaperReplace
