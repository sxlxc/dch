module

public import DCH.Merger.Machine.ReplaceTurnTape
public import DCH.Merger.Machine.ReplaceStartHoused
public import DCH.Merger.Machine.LiveSpace

/-! Explicit source projection for changing the editing direction. Walk both source lists, retain source and public records at their addresses, and initialize the two private rooms of each vertex. The list of writes includes every record touched. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean ClipAccess
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Switch
variable {h : Storage} {root : ℕ} {xs : List Cell} {u w : Cell}

open Startup Startup.Source
open Reclaim (Keeps)
variable {u : Layout} {q : Point} {c : Cell} {i j : ℕ}
local notation "N" => I.left.length+I.right.length

abbrev Words := Fin 9 → Word
abbrev Write := ℕ × Words

def copy (h : Storage) (i : ℕ) : Write :=
  (i,(h.lookup i).getD (fun _ => .nil))

def blank (j : ℕ) : Words := fun f => if f=3 then .ptr j else .nil

def cargo (h : Storage) (c : Cell) : List Write :=
  let a := Layout.pointer h c.addr 2
  let x := Layout.pointer h a 7
  let y := Layout.pointer h x 3
  [copy h c.addr,copy h c.base,copy h a,(x,blank y),(y,fun _ => .nil)]

def collect (h : Storage) : List Cell → TimeM ℕ (List Write)
  | [] => do TimeM.tick 1; pure []
  | c::cs => do
    TimeM.tick 96
    let rest ← collect h cs
    pure (cargo h c++rest)

def header (u : Layout) (h : Storage) : List Write :=
  [copy h u.root,copy h u.l,copy h u.r]

def logRows (u : Layout) (h : Storage) : TimeM ℕ (List Write) := do
  TimeM.tick 68
  let a ← collect h u.A
  let b ← collect h u.B
  pure (header u h++a++b)

def pack : List Write → TimeM ℕ Storage
  | [] => do TimeM.tick 1; pure ∅
  | (i,z)::rs => do
    TimeM.tick 30
    let m ← pack rs
    pure (m.insert i z)

def project (u : Layout) (h : Storage) : TimeM ℕ Storage := do
  let rows ← logRows u h
  pack rows

theorem collected (h : Storage) (xs : List Cell) :
    (collect h xs).ret=xs.flatMap (cargo h) ∧ (collect h xs).time=96*xs.length+1 ∧
      (xs.flatMap (cargo h)).length=5*xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons c xs ih =>
    simp only [collect,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,
      List.flatMap_cons,List.length_append,List.length_cons,ih.1,ih.2.1,ih.2.2,
      show (cargo h c).length=5 from rfl]
    exact ⟨trivial,by omega,by omega⟩

theorem log_eq (u : Layout) (h : Storage) :
    (logRows u h).ret=header u h++(u.A++u.B).flatMap (cargo h) := by
  simp only [logRows,TimeM.ret_bind,TimeM.ret_pure,(collected _ _).1,List.flatMap_append,List.append_assoc]

theorem pack_count (rs : List Write) :
    (pack rs).time=30*rs.length+1 ∧ (pack rs).ret.keys.card≤rs.length := by
  induction rs with
  | nil => simp [pack]
  | cons z rs ih =>
    rcases z with ⟨i,z⟩
    simp only [pack,TimeM.time_bind,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_tick,TimeM.time_pure,
      List.length_cons,insertKeys,ih.1]
    have := Finset.card_insert_le i (pack rs).ret.keys
    constructor <;> omega

theorem projection (p : u.Primary I h) :
    (project u h).time=246*(N)+161 ∧ (project u h).ret.keys.card≤5*(N)+3 := by
  obtain ⟨_,tab⟩ := p.ready
  have a := congrArg List.length tab.left
  have b := congrArg List.length tab.right
  simp only [List.length_map] at a b
  obtain ⟨bill,count⟩ := pack_count (logRows u h).ret
  have len : (logRows u h).ret.length=5*(N)+3 := by
    rw [log_eq,List.length_append,(collected _ _).2.2,List.length_append,a,b]
    exact Nat.add_comm 3 _
  rw [len] at bill count
  refine ⟨?_,count⟩
  rw [project,TimeM.time_bind,bill]
  simp only [logRows,TimeM.time_bind,TimeM.time_pure,TimeM.time_tick,(collected _ _).2.1,a,b]
  omega

end Switch

end DCH.Merger.Physical.PaperReplace
