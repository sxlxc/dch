module

public import DCH.Merger.Machine.ReplaceSymbolicSequence
public import DCH.Merger.TieFixed
public import DCH.Merger.TieHorizon

import Mathlib.Tactic

/-! Fix a scale whose auxiliary coordinates are explicit arithmetic functions of twenty-seven ordered parameters. The parameters are used only to interpret tests on a finite collection of operands. -/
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

namespace Online
open Perturb.Fixed
variable {s : Setting} {A : Finset Point}


abbrev Params := Tie.Horizon × Tie.Dust × Tie.Horizon

def levels : Filter Params := Tie.horizon.curry (Tie.dust.curry Tie.horizon)

instance levels_neBot : levels.NeBot := by unfold levels;infer_instance

def Interprets (s : Setting) (t : Params) :=
  s.outer=Tie.guards t.1 ∧ s.code.send=Tie.image t.2.1 ∧ s.inner=Tie.guards t.2.2

theorem supported (A : Finset Point) :
    ∀ᶠ t in levels,∃s : Setting,s.domain=A ∧ Interprets s t := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [Tie.suitable A] with frame start
  refine eventually_curry_iff.mpr ?_
  filter_upwards [Tie.fixed ((Tie.guards frame).full A)] with dust geometry
  obtain ⟨code,eq⟩ := geometry
  filter_upwards [Tie.suitable code.domain] with guard finish
  exact ⟨⟨A,Tie.guards frame,code,Tie.guards guard,start,finish⟩,rfl,rfl,eq,rfl⟩

def assignment (q : Finset Point × Params) : Setting :=
  if h : ∃s : Setting,s.domain=q.1 ∧ Interprets s q.2 then h.choose
  else (Specialized.realize q.1).choose

def allLevels := (atTop : Filter (Finset Point)).curry levels

instance allLevels_neBot : allLevels.NeBot := by unfold allLevels;infer_instance

def projection : Filter Setting := allLevels.map assignment

instance projection_neBot : projection.NeBot := by unfold projection;infer_instance

theorem lift {P : Setting → Prop} (h : ∀ᶠ A in (atTop : Filter (Finset Point)),
    ∀ᶠ t in levels,∀s : Setting,s.domain=A → Interprets s t → P s) :
    ∀ᶠ s in projection,P s := by
  change ∀ᶠ q in allLevels,P (assignment q)
  refine eventually_curry_iff.mpr ?_
  filter_upwards [h] with B hb
  filter_upwards [supported B,hb] with t ht valid
  unfold assignment
  rw [dite_eq_left ht]
  exact valid _ ht.choose_spec.1 ht.choose_spec.2

def scale : Scale where
  filter := Ultrafilter.of projection
  covers A := Filter.Eventually.filter_mono (Ultrafilter.of_le projection) (lift (by
    filter_upwards [eventually_ge_atTop A] with B sub
    exact Eventually.of_forall fun _ _ eq _ => eq.symm ▸ sub))

theorem transfer {P : Setting → Prop} (h : ∀ᶠ t in levels,∀s,Interprets s t → P s) :
    ∀ᶠ s in (scale.filter : Filter Setting),P s := by
  refine Filter.Eventually.filter_mono (Ultrafilter.of_le projection) (lift ?_)
  exact Eventually.of_forall fun _ => h.mono fun _ good s _ => good s

theorem specification : Merger.Spec (ops scale) Rep State.credit Specialized.rate := spec scale

end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
