module

public import DCH.Merger.Machine.ReplaceTieCall

import Mathlib.Tactic

/-! Relational semantics of a symbolic merger. The auxiliary coordinates have real specializations. The choice of generic interpretations is fixed before creation, independently of all calls. A state represents one heap under specialization. Time, resident size and potential are ordinary natural numbers shared across its interpretations. -/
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

/-- Every fixed finite collection of real inputs is eventually admitted. -/
structure Scale where
  filter : Ultrafilter Setting
  covers : ∀R : Finset Point,∀ᶠ s in (filter : Filter Setting),R⊆s.domain

theorem scales : Nonempty Scale := by
  choose setup domain using Specialized.realize
  let t := (atTop : Filter (Finset Point)).map setup
  refine ⟨Ultrafilter.of t,fun R => Filter.Eventually.filter_mono (Ultrafilter.of_le t) ?_⟩
  change ∀ᶠ i in (atTop : Filter (Finset Point)),R⊆(setup i).domain
  filter_upwards [eventually_ge_atTop R] with i hi
  rw [domain]
  exact hi

abbrev Concrete (s : Setting) := Manager s.inner

structure State (scale : Scale) where
  support : Set Setting
  large : support ∈ scale.filter
  view : ∀s∈support, Concrete s
  root : Setting
  selected : root∈support
  credit : ℕ
  volume : ℕ
  serial : ℕ
  uniform : ∀s,∀m : s∈support,
    (view s m).phi=credit ∧ (view s m).size=volume ∧ (view s m).book.next=serial

variable {scale : Scale} {w : State scale} {s : Setting}

def State.read (w : State scale) (i : ℕ) : Option Point :=
  (Specialized.ops w.root).read (w.view w.root w.selected) i

abbrev Relation := ∀s : Setting,CallResult (Concrete s) → Prop

def project (out : CallResult (State scale)) (s : Setting) (m : s∈out.state.support) :
    CallResult (Concrete s) := ⟨out.state.view s m,out.output,out.time,out.peak⟩

/-- All projections use the actual internal clock and return list. -/
def Runs (R : Relation) (out : CallResult (State scale)) :=
  ∀s,∀m : s∈out.state.support,R s (project out s m)

abbrev Counts := ℕ × ℕ × ℕ × ℕ × ℕ

def counts (out : CallResult (Concrete s)) : Counts :=
  (out.time,out.peak,out.state.phi,out.state.size,out.state.book.next)

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
