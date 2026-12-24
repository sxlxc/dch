module

public import DCH.Merger.RimLegal
public import DCH.Merger.Machine.ReplaceRimSequence
public import DCH.Merger.Machine.ReplaceSpineTurn

/-! Select either input at entry. An edit in the current direction reuses the entire state. A change of side executes the measured directory reinstallation. Keep its charge separate from the paper's Replace budget. -/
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

namespace Mixed
open Threaded (Model)
variable {g : Bool} {U : Finset Point} {cs : List Request} {n : ℕ}

structure Mounted (f : Rim.Frame) (I : Inputs) where
  side : Bool
  fixed : Finset Point
  model : Model (f.pad I) side fixed

namespace Mounted
variable (w : Mounted f I)
def Ready := w.model.Valid
def phi := w.model.phi 125
def loc := w.model.loc
def space := w.model.size
def volume := w.model.base.cabinet.arc.volume
end Mounted

variable {w : Mounted f I}

def change (g d : Bool) (I : Inputs) : ℕ := if d=g then 0 else 1+I.left.length+I.right.length

def fee := (Switch.rate+484)*9
def peak := (96+(Switch.rate+484))*9

inductive Prepare (w : Mounted f I) :
    (d : Bool) → {X : Finset Point} → CallResult (Model (f.pad I) d X) → Prop
  | same : Prepare w w.side ⟨w.model,[],0,w.space⟩
  | switch {v : CallResult (Model.Initial (f.pad I) (!w.side))} (run : Model.Turn w.model v) :
      Prepare w (!w.side) v

structure Prepared (w : Mounted f I) (d : Bool) (v : CallResult (Model (f.pad I) d X)) : Prop where
  ready : v.state.Valid
  loc : v.state.loc.locate=w.loc.locate
  lower : v.state.phi 125≤w.phi
  time : v.time≤fee*change w.side d I
  bound : v.peak≤peak*(1+I.left.length+I.right.length)

theorem prepare (d : Bool) (h : f.Suitable R) (ready : w.Ready) (old : Domain R I) :
    ∃ (X : Finset Point) (v : CallResult (Model (f.pad I) d X)),Prepare w d v ∧ Prepared w d v := by
  obtain ⟨gp,ex⟩ := old.geometry h
  by_cases same : d=w.side
  · subst d
    refine ⟨_,_,.same,ready,rfl,le_rfl,Nat.zero_le _,?_⟩
    have live := (Model.Valid.live ready gp ex).trans (lift_bound f I 96)
    exact live.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right 96 (Switch.rate+484))))
  have turn : d=(!w.side) := by revert same; generalize w.side=b; cases d <;> cases b <;> decide
  subst d
  obtain ⟨v,run,post⟩ := Model.turn ready gp ex
  refine ⟨_,v,.switch run,post.ready,post.same,post.credit 125,?_,
    post.peak.trans (lift_bound f I _)⟩
  rw [change,ite_eq_right same]
  exact post.work.trans (lift_bound f I _)

end Mixed

end Extended

end DCH.Merger.Physical.PaperReplace
