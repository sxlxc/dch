module

public import DCH.Merger.Machine.ReplaceTieComplete
public import DCH.Merger.TiePublic

import Mathlib.Tactic

/-! An interpretation of the auxiliary coordinates on a finite domain. The public interface does not see the guards, the internal priorities or either internal address space. -/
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

structure Setting where
  domain : Finset Point
  outer : Rim.Frame
  code : Tie.Coding (outer.full domain)
  inner : Rim.Frame
  bracket : outer.Suitable domain
  cover : inner.Suitable code.domain

theorem realize (R : Finset Point) : ∃s : Setting,s.domain=R := by
  obtain ⟨f,h⟩ := Rim.Frame.choose R
  obtain ⟨C⟩ := Tie.coding (f.full R)
  obtain ⟨g,k⟩ := Rim.Frame.choose C.domain
  exact ⟨⟨R,f,C,g,h,k⟩,rfl⟩

def issue (s : Setting) (I : Inputs) (raw : CallResult (Manager s.inner)) :
    CallResult (Manager s.inner) :=
  let fee := (enter s.outer I).time+(trim raw.output).time
  ⟨raw.state,(trim raw.output).ret,raw.time+fee,raw.peak+raw.state.size+fee⟩

def ops (s : Setting) : Operations (Manager s.inner) where
  create l r ans := ∃raw,Labelled.Create s.code (enter s.outer ⟨l,r⟩).ret raw ∧
    ans=issue s ⟨l,r⟩ raw
  replace := Labelled.Replace s.code
  read v := v.book.read
  space := Manager.size

def rep (s : Setting) (v : Manager s.inner) (I : Inputs) (name : Point→ℕ) : Prop :=
  ∃idx, Managed s.code v (s.outer.pad I) idx ∧ ∀q∈I.visible,name q=idx q

def startRate := Labelled.createRate*9+11000
def rate := startRate+Labelled.rate*9+10476

theorem bounds : startRate≤rate ∧ Labelled.rate≤rate ∧ Labelled.rate*9≤rate ∧ 10476≤rate := by
  unfold rate
  omega

variable {s : Setting} {v : Manager s.inner} {name : Point → ℕ} {ans : CallResult (Manager s.inner)}
local notation "before_" => Rim.Frame.pad (Setting.outer s) I
local notation "after_" => Rim.Frame.pad (Setting.outer s) (I.replace d p L)
local notation "fits_" => LE.le I.points (Setting.domain s)
local notation "fitsNext_" => LE.le (Inputs.points (I.replace d p L)) (Setting.domain s)
local notation "origin_" => Tie.Book.first I
local notation "fresh_" => Tie.Book.extend (Tie.Book.next (Manager.book v)) name (Inputs.report I (I.replace d p L))

theorem allowed (h : fits_) (ok : I.Legal) : Allowed (s.outer.full s.domain) before_ :=
  ⟨Tie.confined _ h,s.bracket.legal h ok,Tie.guarded s.bracket h⟩

theorem inside (h : fits_) (m : p∈I.visible) : p∈(before_).visible := by
  rw [s.bracket.visible h]
  exact s.outer.outer.member (s.outer.gate.member (s.outer.inner.member m))

theorem read (h : fits_) (ready : rep s v I name) (m : p∈I.visible) :
    (ops s).read v (name p)=some p ∧ name p<v.book.next := by
  obtain ⟨idx,valid,same⟩ := ready
  rw [same _ m]
  exact ⟨valid.locators.2.1 p (inside h m),valid.locators.2.2 p (inside h m)⟩

theorem live (ready : rep s v I name) :
    (ops s).space v≤rate*(1+I.left.length+I.right.length) := by
  obtain ⟨_,valid,_⟩ := ready
  exact (valid.size.trans (lift_bound _ _ _)).trans (Nat.mul_le_mul_right _ bounds.2.2.2)

end Direct.Specialized

end DCH.Merger.Physical.PaperReplace
