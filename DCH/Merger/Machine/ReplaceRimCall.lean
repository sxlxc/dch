module

public import DCH.Merger.RimLegal
public import DCH.Merger.Machine.ReplaceRimEntry

/-! The reached depot executes the same Replace on the extended
chains. Its heap is ready again with the same outer vertices, including
when the original input becomes empty. -/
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

variable {w : Reclaim.Depot (Rim.Frame.pad f I) d X}

def Valid (f : Rim.Frame) (I : Inputs) (w : Reclaim.Depot (f.pad I) d X) :=
  w.Valid ∧ Reclaim.reversible w.cabinet

theorem execute (h : f.Suitable R) (ready : Valid f I w)
    (old : Domain R I) (legal : LegalReplace I d p L) (new_ : Domain R (J)) :
    ∃out : CallResult (Reclaim.Depot (B) d X),
      Reclaim.Run w (w.loc.locate p) L (fun _ => none) 125 out ∧
      Reclaim.BothViews w L 125 out := by
  have step := h.commute old.within legal.present L
  have geo := new_.geometry h
  rw [←step] at geo ⊢
  obtain ⟨ret,run,post,_⟩ := Startup.replace ready.1 ready.2
    (h.edit old.within new_.within legal) (old.geometry h).1 geo.1 (old.geometry h).2 geo.2
    (old.inside h legal.present L)
  exact ⟨ret,run,post⟩

def peakRate := (22+Reclaim.extraPeak 125)*9

structure Returned (I Y : Inputs) (w : Reclaim.Depot (f.pad I) d X)
    (L : List Point) (ret : CallResult (Reclaim.Depot (f.pad Y) d X)) : Prop where
  valid : Valid f Y ret.state
  locators : ret.state.loc.Valid Y
  ordered : ret.output=(I.report Y).map ret.state.loc.locate
  read : ret.output.map ret.state.loc.deref=(I.report Y).map some
  stable : ∀q∈I.points,q∈Y.points → ret.state.loc.locate q=w.loc.locate q
  work : ret.time+ret.state.phi 125≤w.phi 125+Reclaim.rate 125*(1+L.length+(I.report Y).length)
  peak : ret.peak≤peakRate*(1+I.left.length+I.right.length+L.length)
  live : ret.state.space≤198*(1+Y.left.length+Y.right.length)
  volume : ret.state.cabinet.arc.volume≤108*(1+Y.left.length+Y.right.length)

theorem finished (h : f.Suitable R) (ready : Valid f I w)
    (old : Domain R I) (new_ : Domain R Y)
    {ret : CallResult (Reclaim.Depot (Rim.Frame.pad f Y) d X)}
    (post : Reclaim.BothViews w L 125 ret) : Returned I Y w L ret := by
  have out := post.report
  have read := Startup.report_read post.toReturn
  have cost := Startup.report_cost post.toReturn
  rw [h.report old.within new_.within] at out read cost
  refine ⟨⟨post.valid,post.boundaries⟩,new_.read h post.read,out,read,
    fun q m n => post.preserved q (within_pad f m) (within_pad f n),cost,?_,?_,?_⟩
  · have live := post.toReturn.linear ready.1 (old.geometry h).1 (old.geometry h).2
    rw [peakRate,Nat.mul_assoc]
    refine live.trans (Nat.mul_le_mul_left _ ?_)
    obtain ⟨a,b⟩ := f.length I
    omega
  · have size := post.live
    obtain ⟨a,b⟩ := f.length Y
    omega
  · have size := post.volume
    obtain ⟨a,b⟩ := f.length Y
    omega

end Extended

end DCH.Merger.Physical.PaperReplace
