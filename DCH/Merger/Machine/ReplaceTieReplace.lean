module

public import DCH.Merger.Machine.ReplaceTieOpen

import Mathlib.Tactic

/-! The paper's replacement bound for either input in a single interpretation. The only domain restrictions concern the coordinates representable by this interpretation. -/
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


namespace Direct.Specialized
open Tie
open PaperReplace.Extended (lift_bound)
open PaperReplace.Extended.Adapter
open Labelled (Manager Allowed Managed)
variable {Y : Inputs} {R : Finset Point} {f : Rim.Frame}

variable {s : Setting} {v : Manager s.inner} {name : Point → ℕ} {ans : CallResult (Manager s.inner)}
local notation "before_" => Rim.Frame.pad (Setting.outer s) I
local notation "after_" => Rim.Frame.pad (Setting.outer s) (I.replace d p L)
local notation "fits_" => LE.le I.points (Setting.domain s)
local notation "fitsNext_" => LE.le (Inputs.points (I.replace d p L)) (Setting.domain s)
local notation "origin_" => Tie.Book.first I
local notation "fresh_" => Tie.Book.extend (Tie.Book.next (Manager.book v)) name (Inputs.report I (I.replace d p L))

theorem replace_total (h : fits_) (hn : fitsNext_) (ok : I.Legal) (ready : rep s v I name)
    (edit : LegalReplace I d p L) :
    ∃ans,(ops s).replace v d (name p) L ans := by
  obtain ⟨idx,valid,same⟩ := ready
  rw [same p edit.exposed]
  have after := allowed hn edit.result
  rw [←s.bracket.commute h edit.present L] at after
  exact Labelled.replace s.cover (allowed h ok) valid (s.bracket.edit h hn edit) after

structure Returned (s : Setting) (v : Manager s.inner) (I Y : Inputs) (name : Point→ℕ)
    (L : List Point) (ans : CallResult (Manager s.inner)) : Prop where
  valid : rep s ans.state Y (Tie.Book.extend v.book.next name (I.report Y))
  ordered : ans.output=(I.report Y).map (Tie.Book.extend v.book.next name (I.report Y))
  counter : ans.state.book.next=v.book.next+(I.report Y).length
  stable : ∀q∈I.visible,q∈Y.visible → Tie.Book.extend v.book.next name (I.report Y) q=name q
  work : ans.time+ans.state.phi≤v.phi+rate*(1+L.length+ans.output.length)
  peak : ans.peak≤rate*(1+I.left.length+I.right.length+L.length)
  resident : (ops s).space ans.state≤rate*(1+Y.left.length+Y.right.length)
  decoded : ans.output.map ((ops s).read ans.state)=(I.report Y).map some

theorem replace_correct (h : fits_) (hn : fitsNext_) (ok : I.Legal) (ready : rep s v I name)
    (edit : LegalReplace I d p L) (run : (ops s).replace v d (name p) L ans) :
    Returned s v I (J) name L ans := by
  obtain ⟨idx,valid,same⟩ := ready
  rw [same p edit.exposed] at run
  have after := allowed hn edit.result
  have commute := s.bracket.commute h edit.present L
  rw [←commute] at after
  have post := Labelled.Replace.correct s.cover (allowed h ok) valid (s.bracket.edit h hn edit) after run
  rw [commute] at post
  obtain ⟨renewed,order,count,_,charge,peak⟩ := post
  rw [s.bracket.report h hn] at renewed order count
  have names (q) (m : q∈(J).visible) := Tie.Book.extend_agree same m v.book.next
  have output : ans.output=(I.report (J)).map fresh_ :=
    order.trans (List.map_congr_left fun q m => (names q (List.mem_filter.mp m).1).symm)
  have current : rep s ans.state (J) fresh_ := ⟨_,renewed,names⟩
  refine ⟨current,output,count,fun _ m _ => Tie.Book.same_name m,charge.trans ?_,peak.trans ?_,
    live current,?_⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ bounds.2.1) _
  · refine le_trans ?_ (Nat.mul_le_mul_right _ bounds.2.2.1)
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    obtain ⟨a,b⟩ := s.outer.length I
    omega
  · rw [output,List.map_map]
    exact List.map_congr_left fun q m => (read hn current (List.mem_filter.mp m).1).1

theorem replace (h : fits_) (hn : fitsNext_) (ok : I.Legal) (ready : rep s v I name)
    (edit : LegalReplace I d p L) :
    ∃ans,(ops s).replace v d (name p) L ans ∧ Returned s v I (J) name L ans := by
  obtain ⟨ans,run⟩ := replace_total h hn ok ready edit
  exact ⟨ans,run,replace_correct h hn ok ready edit run⟩

end Direct.Specialized

end DCH.Merger.Physical.PaperReplace
