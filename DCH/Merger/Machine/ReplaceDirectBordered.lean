module

public import DCH.Merger.Machine.ReplaceDirectCreate
public import DCH.Merger.Machine.ReplaceRimCreate

import Mathlib.Tactic

/-! Package the two orientations and the eight permanent boundary points behind the merger interface. The input index records the represented lists. Only the stored roots are accessed during replacement. -/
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


namespace Direct.Bordered
open Seeding Rim
open PaperReplace.Extended (Domain within_pad lift_bound)
open PaperReplace.Extended.Adapter
variable {f : Rim.Frame} {R : Finset Point} {Y : Inputs}
local notation "A" => Rim.Frame.pad f I
local notation "B" => Rim.Frame.pad f (I.replace d p L)
local notation "N" => I.left.length+I.right.length

structure State (f : Rim.Frame) where
  inputs : Inputs
  store : Active (f.pad inputs)

def publish (f : Rim.Frame) (I : Inputs) (raw : CallResult (Active (f.pad I))) :
    CallResult (State f) :=
  let fee := (enter f I).time+(trim raw.output).time
  ⟨⟨I,raw.state⟩,(trim raw.output).ret,raw.time+fee,raw.peak+raw.state.size+fee⟩

def finish (Y : Inputs) (raw : CallResult (Active (f.pad Y))) : CallResult (State f) :=
  ⟨⟨Y,raw.state⟩,raw.output,raw.time,raw.peak⟩

def ops (f : Rim.Frame) : Operations (State f) where
  create l r out := (enter f ⟨l,r⟩).ret=f.pad ⟨l,r⟩ ∧
    ∃raw, Direct.Create (f.pad ⟨l,r⟩) false raw ∧ out=publish f ⟨l,r⟩ raw
  replace w d handle L out :=
    ∃Y raw, Direct.Replace w.store d handle L (fun _ => none) 125 raw ∧ out=finish (f:=f) Y raw
  space w := w.store.size
  read w handle := (w.store.read handle).ret

def potential (w : State f) := w.store.phi 125

def rep (w : State f) (I : Inputs) (loc : LocatorTable) : Prop :=
  w.inputs=I ∧ w.store.Valid ∧ loc=w.store.locators

variable {w : State f} {loc : LocatorTable}

theorem read (ok : rep w I loc) (q : Point) (m : q∈I.points) :
    (ops f).read w (loc.locate q)=some q ∧ (w.store.read (loc.locate q)).time=5 := by
  obtain ⟨rfl,valid,rfl⟩ := ok
  exact Model.Valid.read valid _ (within_pad f m)

theorem locators (ok : rep w I loc) :
    loc.Valid I ∧ ∀q∈I.visible,(ops f).read w (loc.locate q)=some q := by
  have r (q) (m : q∈I.visible) := (read ok q (upperVertices_subset _ (mem_upperChain.mp m))).1
  obtain ⟨_,_,rfl⟩ := ok
  exact ⟨r,r⟩

theorem live (ok : rep w I loc) : (ops f).space w≤1152*(1+I.left.length+I.right.length) := by
  obtain ⟨rfl,valid,_⟩ := ok
  exact (Model.Valid.size valid).trans (lift_bound f _ _)

theorem injective (f : Rim.Frame) : Function.Injective f.pad := by
  have wrap (e : Rim.Ends) : Function.Injective e.wrap := by
    intro xs ys eq
    exact List.append_cancel_right (List.cons.inj eq).2
  rintro ⟨l,r⟩ ⟨a,b⟩ eq
  have left : l=a := wrap f.inner (wrap f.outer (congrArg Inputs.left eq))
  have right : r=b := wrap f.gate (wrap f.hidden (congrArg Inputs.right eq))
  rw [left,right]

end Direct.Bordered

end DCH.Merger.Physical.PaperReplace
