module

public import DCH.Merger.RimLegal
public import DCH.Merger.Machine.ReplaceStartCall

/-! The entry conditions of the main program now follow from
the two original chains and the common choice of outer vertices. No
condition on the crossing pattern of the original inputs is required. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Seeding Rim Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Extended
variable {f : Rim.Frame} {R X : Finset Point} {Y : Inputs}
local notation "A" => Rim.Frame.pad f I
local notation "B" => Rim.Frame.pad f (I.replace d p L)
local notation "N" => I.left.length+I.right.length

structure Domain (R : Finset Point) (I : Inputs) : Prop where
  within : I.points⊆R
  legal : I.Legal
  gp : GeneralPosition I.points
  ex : exclusive I

theorem Domain.geometry (ok : Domain R I) (h : f.Suitable R) :
    GeneralPosition (A).points ∧ exclusive (A) := by
  refine ⟨by rw [Rim.Frame.points];exact h.general ok.within ok.gp,?_⟩
  rw [exclusive,(f.sides I).1,(f.sides I).2]
  exact h.disjoint ((Rim.Frame.members I).1.trans ok.within) ((Rim.Frame.members I).2.trans ok.within) ok.ex

theorem Domain.inside (ok : Domain R I) (h : f.Suitable R) (m : p∈I.side d) (L : List Point) :
    Startup.Inside (A) d p L := by
  obtain ⟨lo,hi,w⟩ := h.window ok.within m
  have cover := (h.cover ok.within ok.gp ok.ex d).2
  exact fun _ => ⟨lo,hi,w.cut,cover.weaken w.before w.after⟩

theorem Domain.read (h : f.Suitable R) (ok : Domain R I) {loc : LocatorTable}
    (valid : loc.Valid (A)) : loc.Valid I := by
  intro q m
  apply valid
  rw [h.visible ok.within]
  exact f.outer.member (f.gate.member (f.inner.member m))

theorem within_pad (f : Rim.Frame) (m : p∈I.points) : p∈(f.pad I).points := by
  rw [Rim.Frame.points]
  exact f.hidden.ext _ (f.outer.ext _ (f.gate.ext _ (f.inner.ext _ m)))

theorem Domain.ready (ok : Domain R I) (h : f.Suitable R) (d : Bool) :
    ∃ret : CallResult (Startup.Initial (A) d), Startup.Runs (A) d ret ∧ Startup.Created (A) d ret :=
  Startup.create d (h.legal ok.within ok.legal) (ok.geometry h).1 (ok.geometry h).2
    (h.cover ok.within ok.gp ok.ex d).1

end Extended

end DCH.Merger.Physical.PaperReplace
