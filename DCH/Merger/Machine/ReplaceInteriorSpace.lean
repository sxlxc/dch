module

public import DCH.Merger.Machine.ReplaceSpaceBudget

/-! Bound peak memory for the same execution and the two archives it leaves behind. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset} {a b c e : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {whole : Sites table a b} {part : whole.Local c e} {first last : SiteEnd (I.side (!d)).toFinset ((I.replace d p L).side d).toFinset G}
  {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}

variable {K : Finset Shortcut} {prevTab : CandidateTable (I.side d).toFinset}
  {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {rv : Opposite (K:=K) prevTab whole.bands} {rv' : Opposite (K:=K) nextTab after_.bands}
  {entry phaseWork csp : ℕ}

variable {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))}
  {run : CallResult (StreamState d) → Prop} {res : CallResult (StreamState d)}
  {start : ℕ} {selected : Point→ℕ} {owners : Point→OwnerPair} {faces : Point→EndRow}
  {priorRows : List SiteRow} {dir : ℕ} {addr : Tagged→ℕ} {loc : LocatorTable}
local notation "budget_" => PatchBudget (I:=I) (d:=d) (p:=p) (L:=L) patch rv rv' entry phaseWork csp
local notation "size_" => 1+I.left.length+I.right.length+L.length

theorem RepairResult.space {image : Point→Proposal}
    (ret : RepairResult image run (interiorScratch I d entry phaseWork L.length) patch post v start priorRows selected owners faces room dir addr res loc)
    (bill : budget_) (pass : PhaseStream patch arr phaseWork)
    (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (cuts : ∀g∈G,g.Local (upperClosure S) (upperClosure V))
    (rev : ∀k∈K,k.Local (upperClosure V) (upperClosure S))
    (dom : ∀x∈Set.Icc a.point.1 b.point.1,InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x) :
    res.peak≤v.size+interiorScale csp*(size_) ∧
    ArchiveSpace.volume after_ rv'≤12*((J).left.length+(J).right.length) := by
  have oldDom (x) (m : x∈Set.Icc a.point.1 b.point.1) :=
    And.intro (dom _ m).1 (span_before legal.shrinking (dom _ m).2)
  obtain ⟨both,apart⟩ := input_geometry I d gp ex
  have energy := (ArchiveSpace.linear whole rv both apart cuts rev oldDom csp).2
  have prev := energy.trans (Nat.mul_le_mul_left _ ((source_count I d).trans
    (show I.left.length+I.right.length≤1+I.left.length+I.right.length+L.length from by omega)))
  have effort := phase_space (entry:=entry) (effort:=phaseWork) (n:=L.length)
    (by have := bill.charge;omega) prev (by omega) (by omega)
  have out : res.output.length≤(J).visible.length := by
    rw [ret.report,List.length_map]
    exact List.length_filter_le ..
  have raw := pass.paid
  rw [pass.length] at raw
  have peak := scratch_space (d:=d) effort raw pass.oldSize patch.count (interior_le patch.window.live) out
  have actual := ret.peak
  refine ⟨by omega,?_⟩
  obtain ⟨afterGeo,afterDis⟩ := input_geometry (J) d gp' ex'
  have next := source_count (J) d
  rw [fixedSide] at afterGeo afterDis next
  refine (ArchiveSpace.linear after_ rv' afterGeo afterDis
    (fun g m => (cuts g m).shrink Set.Subset.rfl legal.shrinking)
    (fun k m => (rev k m).shrink legal.shrinking Set.Subset.rfl) ?_ csp).1.trans (Nat.mul_le_mul_left _ next)
  rw [bill.low,bill.high]
  exact dom

end DCH.Merger.Physical.PaperReplace
