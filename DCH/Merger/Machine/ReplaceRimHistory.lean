module

public import DCH.Merger.RimLegal
public import DCH.Merger.Machine.ReplaceRimReturn

/-! Describe a finite input history independently of the chosen
outer vertices and representation. Its budget counts only the actual
input and report lengths and one unit per call. -/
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

structure Request where
  side : Bool
  pivot : Point
  fresh : List Point

namespace Request

def apply (c : Request) (I : Inputs) := I.replace c.side c.pivot c.fresh

def size (c : Request) (I : Inputs) := 1+c.fresh.length+(I.report (c.apply I)).length

def Legal (c : Request) (I : Inputs) :=
  LegalReplace I c.side c.pivot c.fresh ∧ GeneralPosition (c.apply I).points ∧ exclusive (c.apply I)

end Request

def targets : Inputs → List Request → Finset Point
  | I,[] => I.points
  | I,c::cs => I.points∪targets (c.apply I) cs

def finish : Inputs → List Request → Inputs
  | I,[] => I
  | I,c::cs => finish (c.apply I) cs

def budget : Inputs → List Request → ℕ
  | _,[] => 0
  | I,c::cs => c.size I+budget (c.apply I) cs

def Safe : Inputs → List Request → Prop
  | _,[] => True
  | I,c::cs => c.Legal I ∧ Safe (c.apply I) cs

def SameSide (d : Bool) (cs : List Request) : Prop := ∀c∈cs,c.side=d

variable {cs : List Request}

theorem initial (I : Inputs) (cs : List Request) : I.points⊆targets I cs := by
  cases cs
  · exact Finset.Subset.refl _
  · exact Finset.subset_union_left

theorem next {c : Request} (safe : Safe I (c::cs)) (sub : targets I (c::cs)⊆R) :
    Domain R (c.apply I) ∧ Safe (c.apply I) cs ∧ targets (c.apply I) cs⊆R := by
  obtain ⟨⟨leg,gp,ex⟩,later⟩ := safe
  have after : targets (c.apply I) cs⊆R := Finset.subset_union_right.trans sub
  exact ⟨⟨(initial _ _).trans after,leg.result,gp,ex⟩,later,after⟩

theorem telescope {a b h g k cost work : ℕ}
    (one : cost+g≤h+Reclaim.rate 125*a)
    (two : work+k≤g+Reclaim.rate 125*b) :
    cost+work+k≤h+Reclaim.rate 125*(a+b) := by
  rw [Nat.mul_add]
  omega

end Extended

end DCH.Merger.Physical.PaperReplace
