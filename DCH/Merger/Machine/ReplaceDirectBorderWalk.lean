module

public import DCH.Merger.Machine.ReplaceDirectBorderEdit
public import DCH.Merger.Machine.ReplaceRimHistory

import Mathlib.Tactic

/-! Mixed left and right edits telescope with the same potential. Calls include side selection and the public locator lookup. -/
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

open PaperReplace.Extended (Request Safe targets budget)
variable {w z : State f} {loc last : LocatorTable} {cs : List Request}
  {c : Request} {ticks : ℕ}
local notation "final_" => PaperReplace.Extended.finish I cs

inductive Walk (f : Rim.Frame) : Inputs → State f → LocatorTable → List Request →
    State f → LocatorTable → ℕ → Prop where
  | nil {I : Inputs} {w : State f} {loc : LocatorTable} (valid : rep w I loc) : Walk f I w loc [] w loc 0
  | cons {I : Inputs} {w : State f} {loc : LocatorTable} {c : Request} {r : CallResult (State f)} {next : LocatorTable} {cs : List Request}
      {z : State f} {last : LocatorTable} {ticks : ℕ}
      (valid : rep w I loc)
      (run : (ops f).replace w c.side (loc.locate c.pivot) c.fresh r)
      (post : Returned w I (c.apply I) loc c.fresh r next)
      (tail : Walk f (c.apply I) r.state next cs z last ticks) :
      Walk f I w loc (c::cs) z last (r.time+ticks)

theorem Walk.paid (trace : Walk f I w loc cs z last ticks) :
    rep z final_ last ∧ ticks+potential z≤potential w+rate*budget I cs := by
  induction trace with
  | nil valid => exact ⟨valid,by simp [budget]⟩
  | @cons I w loc c r next cs z last ticks _ _ post _ ih =>
    have one := post.work
    rw [post.ordered,List.length_map] at one
    refine ⟨ih.1,?_⟩
    rw [budget,Request.size,Nat.mul_add rate (1+c.fresh.length+_)]
    omega

theorem walk (h : f.Suitable R) (ok : rep w I loc) (old : Domain R I)
    (safe : Safe I cs) (sub : targets I cs⊆R) :
    ∃z last ticks,Walk f I w loc cs z last ticks := by
  induction cs generalizing I w loc with
  | nil => exact ⟨_,_,_,.nil ok⟩
  | cons c cs ih =>
    obtain ⟨after,later,within⟩ := PaperReplace.Extended.next safe sub
    obtain ⟨r,run,next,post⟩ := replace h ok old safe.1.1 after
    obtain ⟨z,last,ticks,trace⟩ := ih post.valid after later within
    exact ⟨z,last,_,.cons ok run post trace⟩

theorem sequence (legal : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (safe : Safe I cs) :
    ∃f start loc z last ticks, (ops f).create I.left I.right start ∧
      rep start.state I loc ∧ start.output=I.visible.map loc.locate ∧
      start.peak≤rate*(1+I.left.length+I.right.length) ∧
      Walk f I start.state loc cs z last ticks ∧ rep z final_ last ∧
      start.time+ticks+potential z≤rate*(1+I.left.length+I.right.length+budget I cs) := by
  obtain ⟨f,h⟩ := Rim.Frame.choose (targets I cs)
  have old : Domain (targets I cs) I := ⟨PaperReplace.Extended.initial I cs,legal,gp,ex⟩
  obtain ⟨start,build⟩ := create_total h old
  obtain ⟨loc,ok,order,cost,space⟩ := create_correct h old build
  obtain ⟨z,last,ticks,trace⟩ := walk h ok old safe (Finset.Subset.refl _)
  obtain ⟨valid,paid⟩ := trace.paid
  refine ⟨f,start,loc,z,last,ticks,build,ok,order,space,trace,valid,?_⟩
  rw [Nat.mul_add rate (1+I.left.length+I.right.length)]
  omega

theorem one_call (initial : I.Legal) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) :
    ∃f start loc r next, (ops f).create I.left I.right start ∧
      rep start.state I loc ∧ start.output=I.visible.map loc.locate ∧
      start.time+potential start.state≤rate*(1+I.left.length+I.right.length) ∧
      start.peak≤rate*(1+I.left.length+I.right.length) ∧
      (ops f).read start.state (loc.locate p)=some p ∧
      (ops f).replace start.state d (loc.locate p) L r ∧
      Returned start.state I (J) loc L r next := by
  obtain ⟨f,h⟩ := Rim.Frame.choose (I.points∪(J).points)
  have before : Domain (I.points∪(J).points) I := ⟨Finset.subset_union_left,initial,gp,ex⟩
  have after : Domain (I.points∪(J).points) (J) := ⟨Finset.subset_union_right,legal.result,gp',ex'⟩
  obtain ⟨start,build⟩ := create_total h before
  obtain ⟨loc,ok,order,cost,space⟩ := create_correct h before build
  obtain ⟨r,run,next,post⟩ := replace h ok before legal after
  exact ⟨f,start,loc,r,next,build,ok,order,cost,space,(locators ok).2 _ legal.exposed,run,post⟩

end Direct.Bordered

end DCH.Merger.Physical.PaperReplace
