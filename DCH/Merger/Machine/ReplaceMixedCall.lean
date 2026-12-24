module

public import DCH.Merger.RimLegal
public import DCH.Merger.Machine.ReplaceMixedEdit

/-! Execute a Replace request against a merger whose last call could have edited either side. Forward the original locator through any physical reorientation and charge the two parts separately. -/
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

variable {w : Mounted f I} {z : Mounted f Y} {c : Request}

def combine {d : Bool} (before : CallResult (Model (f.pad I) d X))
    (after : CallResult (Model (f.pad Y) d X)) : CallResult (Mounted f Y) :=
  ⟨⟨d,X,after.state⟩,after.output,before.time+after.time,max before.peak after.peak⟩

def Runs (w : Mounted f I) (d : Bool) (handle : ℕ) (L : List Point)
    (out : CallResult (Mounted f Y)) : Prop :=
  ∃ (X : Finset Point) (before : CallResult (Model (f.pad I) d X))
    (after : CallResult (Model (f.pad Y) d X)),
    Prepare w d before ∧ Model.Run before.state handle L (fun _ => none) 125 after ∧
    out=combine before after

def peakRate := peak+scratch

structure Post (w : Mounted f I) (c : Request) (out : CallResult (Mounted f (c.apply I))) : Prop where
  ready : out.state.Ready
  side : out.state.side=c.side
  locators : out.state.loc.Valid (c.apply I)
  ordered : out.output=(I.report (c.apply I)).map out.state.loc.locate
  read : out.output.map out.state.loc.deref=(I.report (c.apply I)).map some
  stable : ∀q∈I.points,q∈(c.apply I).points → out.state.loc.locate q=w.loc.locate q
  work : out.time+out.state.phi≤w.phi+Model.fee 125*c.size I+fee*change w.side c.side I
  peak : out.peak≤peakRate*(1+I.left.length+I.right.length+c.fresh.length)
  live : out.state.space≤864*(1+(c.apply I).left.length+(c.apply I).right.length)
  volume : out.state.volume≤108*(1+(c.apply I).left.length+(c.apply I).right.length)

theorem cost {before : CallResult (Model (f.pad I) d X)} {after : CallResult (Model (f.pad Y) d X)}
    (z : Prepared w d before) (y : Edited I Y before.state L after) :
    before.time+after.time+after.state.phi 125≤w.phi+
      Model.fee 125*(1+L.length+(I.report Y).length)+fee*change w.side d I ∧
    max before.peak after.peak≤peakRate*(1+I.left.length+I.right.length+L.length) := by
  have one := z.lower
  have two := z.time
  have three := y.work
  have left := z.bound
  have right := y.peak
  rw [peakRate,Nat.add_mul]
  have ge := Nat.mul_le_mul_left peak (Nat.le_add_right (1+I.left.length+I.right.length) L.length)
  constructor <;> omega

theorem call (h : f.Suitable R) (ready : w.Ready) (old : Domain R I)
    (legal : LegalReplace I c.side c.pivot c.fresh) (new_ : Domain R (c.apply I)) :
    ∃out : CallResult (Mounted f (c.apply I)),
      Runs w c.side (w.loc.locate c.pivot) c.fresh out ∧ Post w c out := by
  obtain ⟨X,before,prepare_,z⟩ := prepare c.side h ready old
  obtain ⟨after,run,post⟩ := edit h z.ready old legal new_
  obtain ⟨time,space⟩ := cost z post
  rw [z.loc] at run
  refine ⟨combine before after,⟨X,before,after,prepare_,run,rfl⟩,
    ⟨post.valid,rfl,post.locators,post.ordered,post.read,?_,time,space,post.live,post.volume⟩⟩
  intro q m k
  rw [←z.loc]
  exact post.stable q m k

end Mixed

end Extended

end DCH.Merger.Physical.PaperReplace
