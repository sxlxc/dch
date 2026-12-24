module

public import DCH.Merger.RimLegal
public import DCH.Merger.Machine.ReplaceRimCall

/-! Charge execution of the two input adapters and the removal
of the six artificial output handles. The trim loop looks three links
ahead and allocates just one result cell per genuine handle. -/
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

namespace Adapter

def copy (q : Point) : List Point → TimeM ℕ (List Point)
  | [] => do
    TimeM.tick 8
    pure [q]
  | z::zs => do
    TimeM.tick 10
    let tail ← copy q zs
    pure (z::tail)

theorem copy_exact (q : Point) (xs : List Point) :
    (copy q xs).ret=xs++[q] ∧ (copy q xs).time=10*xs.length+8 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons z zs ih =>
    simp only [copy,TimeM.time_bind,TimeM.ret_bind,TimeM.time_tick,TimeM.ret_pure,
      TimeM.time_pure,ih.1,ih.2,List.length_cons,List.cons_append]
    exact ⟨trivial,by omega⟩

def extend (e : Ends) (xs : List Point) : TimeM ℕ (List Point) := do
  let ys ← copy e.right xs
  TimeM.tick 8
  pure (e.left::ys)

def enter (f : Rim.Frame) (I : Inputs) : TimeM ℕ Inputs := do
  let a ← extend f.inner I.left
  let b ← extend f.gate I.right
  let x ← extend f.outer a
  let y ← extend f.hidden b
  TimeM.tick 4
  pure ⟨x,y⟩

theorem entry (f : Rim.Frame) (I : Inputs) :
    (enter f I).ret=f.pad I ∧ (enter f I).time=20*(I.left.length+I.right.length)+108 := by
  simp only [enter,extend,TimeM.time_bind,TimeM.ret_bind,TimeM.time_tick,TimeM.ret_pure,
    TimeM.time_pure,(copy_exact ..).1,(copy_exact ..).2,List.length_append,List.length_cons,List.length_nil]
  exact ⟨rfl,by omega⟩

def endTrim : List ℕ → TimeM ℕ (List ℕ)
  | i::j::k::l::tail => do
    TimeM.tick 12
    let rest ← endTrim (j::k::l::tail)
    pure (i::rest)
  | _ => do
    TimeM.tick 6
    pure []

theorem end_trim (xs : List ℕ) (i j k : ℕ) :
    (endTrim (xs++[i,j,k])).ret=xs ∧ (endTrim (xs++[i,j,k])).time=12*xs.length+6 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b,c,tail,eq⟩ : ∃a b c tail,xs++[i,j,k]=a::b::c::tail := by
      cases xs with
      | nil => exact ⟨_,_,_,_,rfl⟩
      | cons p ps =>
        cases ps with
        | nil => exact ⟨_,_,_,_,rfl⟩
        | cons q qs => cases qs <;> exact ⟨_,_,_,_,rfl⟩
    rw [eq] at ih
    rw [List.cons_append,eq,endTrim]
    simp only [TimeM.time_bind,TimeM.ret_bind,TimeM.time_tick,TimeM.ret_pure,
      TimeM.time_pure,ih.1,ih.2,List.length_cons]
    exact ⟨trivial,by omega⟩

def trim (xs : List ℕ) : TimeM ℕ (List ℕ) := do
  TimeM.tick 12
  endTrim (xs.drop 3)

theorem trim_exact (f : Rim.Frame) (xs : List Point) (loc : Point → ℕ) :
    let out := trim ((f.visible xs).map loc)
    out.ret=xs.map loc ∧ out.time=12*xs.length+18 := by
  have e := end_trim (xs.map loc) (loc f.inner.right) (loc f.gate.right) (loc f.outer.right)
  simp only [Rim.Frame.visible,Ends.wrap,List.map_append,List.map_cons,List.map_nil,List.cons_append,
    List.append_assoc,List.nil_append,trim,TimeM.time_bind,TimeM.ret_bind,TimeM.time_tick,
    List.drop_succ_cons,List.drop_zero,e.1,e.2,List.length_map]
  exact ⟨trivial,by omega⟩

end Adapter

end Extended

end DCH.Merger.Physical.PaperReplace
