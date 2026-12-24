module

public import DCH.Merger.Machine.ReplaceTieLabel

import Mathlib.Tactic

/-! A linear pass emits marked occurrences and their geometric interpretations for the internal merger. The point payload travels with its symbolic coordinate. -/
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


namespace Direct.Labelled
open Seeding Rim Tie
open PaperReplace.Extended (Domain)
open Bordered (State)
variable {f : Rim.Frame} {R H K : Finset Point} {Y : Inputs} {C : Tie.Coding R}
  {w z : Bordered.State f} {loc next : LocatorTable} {a b : Tie.Mark}
  {ms : List Tie.Mark}

variable {b0 b1 : Core f} {out : CallResult (Core f)} {raw : CallResult (Bordered.State f)}
local notation "home_" => Tie.Coding.paint C H I
local notation "new_" => Tie.Coding.paint C K Y
local notation "stock_" => Tie.Coding.domain C

def row (d : Bool) (xs : List Point) := xs.map (Tie.mark ∅ d)

def load (C : Tie.Coding R) (d : Bool) : List Point → TimeM ℕ (List Tie.Mark × List Point)
  | [] => do
    TimeM.tick 3
    pure ([],[])
  | p::xs => do
    TimeM.tick 18
    let tail ← load C d xs
    let m := Tie.mark ∅ d p
    pure (m::tail.1,C.send m::tail.2)

theorem load_spec (C : Tie.Coding R) (d : Bool) (xs : List Point) :
    (load C d xs).ret=(row d xs,C.encode d xs) ∧ (load C d xs).time=18*xs.length+3 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons p xs ih =>
    simp only [load,TimeM.time_bind,TimeM.ret_bind,TimeM.time_tick,TimeM.time_pure,TimeM.ret_pure,
      ih.1,ih.2,List.length_cons]
    exact ⟨rfl,by omega⟩

theorem mapped (C : Tie.Coding R) (d : Bool) (xs : List Point) :
    C.encode d xs=(row d xs).map C.send := by rw [row,List.map_map];rfl

def populate (w : Bordered.State f) (left right : List Tie.Mark) : TimeM ℕ Labels := do
  let first ← stampSource w false empty left
  stampSource w true first right

theorem populate_spec (ready : Bordered.rep w (C.paint ∅ I) loc) (ok : Allowed R I) :
    let labels := populate w (row false I.left) (row true I.right)
    Stored C ⟨w,labels.ret⟩ I ∅ loc ∧ labels.time=16*(I.left.length+I.right.length)+28 := by
  have left := stampSource_spec (d:=false) ready (mapped C false I.left) empty
  have right := stampSource_spec (d:=true) ready (mapped C true I.right)
    (write empty (address C w false) (row false I.left))
  simp only [populate,TimeM.ret_bind,TimeM.time_bind,left.1,left.2,right.1,right.2]
  refine ⟨⟨ready,?_⟩,by simp only [row,List.length_map];omega⟩
  have get (d : Bool) (a) (m : a∈row d (I.side d)) :
      a∈marks I ∅ ∧ place C w a=address C w d a := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
    exact ⟨on_marks _ _ _ (on_mem _ hp),by rw [place,mark_side]⟩
  intro a ma
  dsimp only
  have unique (d : Bool) (b) (m : b∈row d (I.side d)) (eq : place C w a=address C w d b) : a=b :=
    places ok ready ma (get d b m).1 (eq.trans (get d b m).2.symm)
  rcases Finset.mem_union.mp ma with mem|mem
  · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp mem
    have l : Tie.mark ∅ false p∈row false I.left :=
      List.mem_map_of_mem (List.mem_toFinset.mp hp)
    have keep (b) (m : b∈row true I.right) (eq : place C w (Tie.mark ∅ false p)=address C w true b) : False := by
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
      have ne := congrArg Tie.Mark.side (unique true _ m eq)
      simp only [mark_side,Bool.false_eq_true] at ne
    rw [keep_write keep,(get false _ l).2]
    exact at_write l (fun _ h e => unique false _ h ((get false _ l).2.trans e))
  · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp mem
    have r : Tie.mark ∅ true p∈row true I.right := List.mem_map_of_mem (List.mem_toFinset.mp hp)
    rw [(get true _ r).2]
    exact at_write r (fun _ h e => unique true _ h ((get true _ r).2.trans e))

end Direct.Labelled

end DCH.Merger.Physical.PaperReplace
