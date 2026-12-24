module

public import DCH.Merger.Machine.ReplaceSymbolicCredit
public import DCH.Merger.Machine.ReplaceSearchLog

import Mathlib.Tactic

/-! Extract the observed queue, including each intermediate heap. Publication and retirement keep the incoming pointers for the actual returned locators. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct.Symbolic
open Filter
open Specialized (Setting)
open Labelled (Manager)
variable {Y : Inputs}
namespace Online.Search
open Tie (Payload)
open BridgeCode (Reg)
variable {s : Setting} {D : Finset Payload}
variable {was : Storage} {t v : BridgeCode.Mem} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {room : Point→Bool→ℕ}
  {dir : ℕ} {addr : Tagged→ℕ} {h : Storage}

structure Journal where
  C : RepairBatch.Context
  start : BridgeCode.Mem
  tickets : List Ticket
  now : Ray → Option RayRow
  end_ : List Point
  finite_ : List (Option ExecutedSearch)
  rays : List (Option ExecutedSearch)
  gap : Option ExecutedSearch
  h₁ : Storage
  h₂ : Storage
  h₃ : Storage

namespace Journal
variable {j : Journal}

def native (j : Journal) := replacementTime j.C.link j.finite_ j.rays j.gap

structure Logged (j : Journal) (I Y : Inputs) (p : Point) (loc : Point → ℕ)
    (chain : Bool → List Cell) (h : Storage) : Prop where
  pointers : j.C.loc=loc
  sources : j.C.xs=chain
  opened : RepairBatch.Prepared j.C I Y p j.start
  served : History j.C Y j.start.heap j.h₁ j.tickets j.finite_
  sided : Results j.C I Y p j.now j.h₁ j.h₂ allRays j.rays
  final_ : GapResult j.C I Y j.end_ j.h₂ j.h₃ j.gap
  kept : ∀q∈Y.points,∀f,FingerTree.Code.read h (loc q) 5=some f →
    FingerTree.Code.read j.h₃ (loc q) 5=some f

def paid (j : Journal) (I Y : Inputs) (n : ℕ) :=
  j.native+bridgePotential Y ∅ 0*potentialScale≤fixedCost 4+(2*n+20)*perTicket 4+
    (2*n+21)*searchCost 0+(bridgePotential I ∅ 0+n*(0+4)+16)*potentialScale

def Executes (j : Journal) (Y : Inputs) (s : Setting) (D : Finset Payload)
    (m m' : Heap) (k : ℕ) :=
  Costed Y j.C s D j.start j.finite_ j.rays j.gap j.h₃ m m' k

theorem Logged.run {loc : Point → ℕ} {chain : Bool → List Cell} {m : Heap}
    (logged : j.Logged I Y p loc chain h) (rep : Mirrors m j.start.heap D s)
    (ok : Good s D) (sub : Y.points⊆D.image (point s)) (gp : GeneralPosition Y.points) :
    ∃m' k,j.Executes Y s D m m' k ∧ (∀q∈Y.points,∀f,
      FingerTree.Code.read h (loc q) 5=some f → lookup m' (loc q) 5=ptr f) := by
  obtain ⟨m',k,run⟩ := costed rep ok sub gp.triples logged.opened logged.served logged.sided logged.final_
  exact ⟨m',k,run,fun q mq f got => run.public_ _ _ (logged.kept q mq f got)⟩

end Journal

end Online.Search

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
