module

public import DCH.Merger.Machine.ReplaceSymbolicFamily

import Mathlib.Tactic

/-! Bounded natural counters specialize to standard values. This is a proof of existence of a run in the symbolic semantics. It does not iterate over the possible choices of the auxiliary points. -/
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

variable {scale : Scale} {w : State scale} {s : Setting} {out : CallResult (State scale)}
  {loc : LocatorTable} {R : Relation}
local notation "arena_" => (Ultrafilter.toFilter (Scale.filter scale))

def Fits (R : Relation) (ids : List ℕ) (c : Counts) (s : Setting) : Prop :=
  ∃z : Concrete s,R s ⟨z,ids,c.1,c.2.1⟩ ∧
    z.phi=c.2.2.1 ∧ z.size=c.2.2.2.1 ∧ z.book.next=c.2.2.2.2

theorem gather (ids : List ℕ) (upper : Counts)
    (run : ∀ᶠ s in arena_,∃raw : CallResult (Concrete s),
      R s raw ∧ raw.output=ids ∧ counts raw≤upper) :
    ∃out : CallResult (State scale),Runs R out := by
  have small : ∀ᶠ s in arena_,∃c∈Set.Iic upper,Fits R ids c s := by
    filter_upwards [run] with s hs
    obtain ⟨⟨z,values,cost,peak⟩,exec,eq,limit⟩ := hs
    change values=ids at eq
    subst values
    exact ⟨_,limit,z,exec,rfl,rfl,rfl⟩
  obtain ⟨c,_,large⟩ := (Ultrafilter.eventually_exists_mem_iff
    (f:=scale.filter) (P:=Fits R ids) (Set.finite_Iic upper)).mp small
  let support := {s | Fits R ids c s}
  have realizations (s : Setting) (m : s∈support) :
      ∃z : Concrete s,R s ⟨z,ids,c.1,c.2.1⟩ ∧
        z.phi=c.2.2.1 ∧ z.size=c.2.2.2.1 ∧ z.book.next=c.2.2.2.2 := m
  choose view checked using realizations
  obtain ⟨root,good⟩ := large.exists
  let state : State scale := ⟨support,large,view,root,good,c.2.2.1,c.2.2.2.1,c.2.2.2.2,
    fun s m => (checked s m).2⟩
  exact ⟨⟨state,ids,c.1,c.2.1⟩,fun s m => (checked s m).1⟩

theorem Runs.witness (run : Runs R out) (input : Finset Point) :
    ∃s : Setting,∃m : s∈out.state.support,input⊆s.domain ∧ R s (project out s m) := by
  have live : ∀ᶠ s in arena_,s∈out.state.support := out.state.large
  obtain ⟨s,m,sub⟩ := (live.and (scale.covers input)).exists
  exact ⟨s,m,sub,run s m⟩

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
