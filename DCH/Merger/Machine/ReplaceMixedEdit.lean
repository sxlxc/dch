module

public import DCH.Merger.Machine.ReplaceMixedEntry

/-! Use the linked state on the extended inputs and recover exactly the real report, including at either end. -/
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

variable {w : Model (Rim.Frame.pad f I) d X}

def scratch := Model.scratch 125*9

structure Edited (I Y : Inputs) (w : Model (f.pad I) d X) (L : List Point)
    (ret : CallResult (Model (f.pad Y) d X)) : Prop where
  valid : ret.state.Valid
  locators : ret.state.loc.Valid Y
  ordered : ret.output=(I.report Y).map ret.state.loc.locate
  read : ret.output.map ret.state.loc.deref=(I.report Y).map some
  stable : ∀q∈I.points,q∈Y.points → ret.state.loc.locate q=w.loc.locate q
  work : ret.time+ret.state.phi 125≤w.phi 125+Model.fee 125*(1+L.length+(I.report Y).length)
  peak : ret.peak≤scratch*(1+I.left.length+I.right.length+L.length)
  live : ret.state.size≤864*(1+Y.left.length+Y.right.length)
  volume : ret.state.base.cabinet.arc.volume≤108*(1+Y.left.length+Y.right.length)

theorem unpad (h : f.Suitable R) (old : Domain R I) (new_ : Domain R Y)
    {ret : CallResult (Model (Rim.Frame.pad f Y) d X)}
    (post : Model.Post w L 125 ret) : Edited I Y w L ret := by
  have out := post.report
  have cost := post.work
  rw [out,List.length_map] at cost
  rw [h.report old.within new_.within] at out cost
  have read := new_.read h post.read
  refine ⟨post.valid,read,out,?_,fun q m n =>
    post.preserved q (within_pad f m) (within_pad f n),cost,?_,?_,?_⟩
  · rw [out,List.map_map]
    exact List.map_congr_left (fun _ m => read _ (List.mem_filter.mp m).1)
  · rw [scratch,Nat.mul_assoc]
    refine post.peak.trans (Nat.mul_le_mul_left _ ?_)
    obtain ⟨a,b⟩ := f.length I
    omega
  · have size := post.live
    obtain ⟨a,b⟩ := f.length Y
    omega
  · have size := post.volume
    obtain ⟨a,b⟩ := f.length Y
    omega

theorem edit (h : f.Suitable R) (ready : w.Valid)
    (old : Domain R I) (legal : LegalReplace I d p L) (new_ : Domain R (J)) :
    ∃out : CallResult (Model (B) d X),
      Model.Run w (w.loc.locate p) L (fun _ => none) 125 out ∧ Edited I (J) w L out := by
  have step := h.commute old.within legal.present L
  have geo := new_.geometry h
  have range := Startup.inRange ready.base ready.boundaries (old.inside h legal.present L)
  rw [←step] at geo
  have actual := ready.replace (h.edit old.within new_.within legal)
    (old.geometry h).1 geo.1 (old.geometry h).2 geo.2 range
  rw [step] at actual
  obtain ⟨ret,run,post⟩ := actual
  exact ⟨ret,run,unpad h old new_ post⟩

end Mixed
end Extended

end DCH.Merger.Physical.PaperReplace
