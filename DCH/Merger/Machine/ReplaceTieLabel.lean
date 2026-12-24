module

public import DCH.Merger.Machine.ReplaceTiePacket

import Mathlib.Tactic

/-! Each exposed handle recovers the original point and the owner in constant time. The proof also tracks payloads on currently hidden occurrences. -/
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

structure Allowed (R : Finset Point) (I : Inputs) : Prop where
  subset : I.points⊆R
  legal : I.Legal
  guard : Tie.Guarded I

theorem Allowed.domain (ok : Allowed R I) (C : Tie.Coding R) (H : Finset Point) :
    Domain C.domain (C.paint H I) :=
  ⟨C.confined ok.subset H,C.legal ok.subset ok.legal H,C.gp ok.subset ok.legal H,C.disjoint ok.subset H⟩

structure Core (f : Rim.Frame) where
  raw : Bordered.State f
  fields : Labels

def place (C : Tie.Coding R) (w : Bordered.State f) (a : Tie.Mark) :=
  address C w a.side a

def Core.find (s : Core f) (i : ℕ) : TimeM ℕ Tie.Mark := do
  TimeM.tick 6
  let k := match s.raw.link i with
    | some (.ptr j) => j
    | _ => 0
  pure (s.fields k)

def Core.phi (s : Core f) := Bordered.potential s.raw

/-- One extra field group per supported base, included even for frame points. -/
def Core.size (s : Core f) := (Bordered.ops f).space s.raw+
  (f.pad s.raw.inputs).left.length+(f.pad s.raw.inputs).right.length

structure Stored (C : Tie.Coding R) (s : Core f) (I : Inputs) (H : Finset Point)
    (loc : LocatorTable) : Prop where
  ready : Bordered.rep s.raw (C.paint H I) loc
  tags : ∀a∈marks I H,s.fields (place C s.raw a)=a

variable {b0 b1 : Core f} {out : CallResult (Core f)} {raw : CallResult (Bordered.State f)}
local notation "home_" => Tie.Coding.paint C H I
local notation "new_" => Tie.Coding.paint C K Y
local notation "stock_" => Tie.Coding.domain C

theorem marked (m : a∈marks I H) (C : Tie.Coding R) :
    C.send a∈(C.paint H I).side a.side := by
  rw [C.side]
  obtain ⟨mem,eq⟩ := mem_marks.mp m
  exact List.mem_map.mpr ⟨_,mem,congrArg C.send eq.symm⟩

theorem places (ok : Allowed R I) (ready : Bordered.rep w home_ loc)
    (ma : a∈marks I H) (mb : b∈marks I H) (same : place C w a=place C w b) : a=b :=
  C.injective (within H ok.subset ma) (within H ok.subset mb)
    (Bordered.base_injective ready (marked ma C) (marked mb C) same)

theorem Core.find_time (s : Core f) (i : ℕ) : (s.find i).time=6 := rfl

theorem Stored.find (h : f.Suitable stock_) (ok : Allowed R I) (good : Stored C b0 I H loc)
    (m : a∈marks I H) : (b0.find (loc.locate (C.send a))).ret=a := by
  have link := Bordered.link good.ready ((ok.domain C H).geometry h).2 (marked m C)
  simp only [Core.find,TimeM.ret_bind,TimeM.ret_pure,link]
  exact good.tags a m

theorem Stored.cell (h : f.Suitable stock_) (ok : Allowed R I) (good : Stored C b0 I H loc)
    (m : p∈I.points) : (b0.find (loc.locate (C.top I H p))).ret=key I H p :=
  good.find h ok (key_mem H m)

theorem Stored.size (good : Stored C b0 I H loc) :
    b0.size≤1160*(1+I.left.length+I.right.length) := by
  have held := Bordered.live good.ready
  have eq := good.ready.1
  obtain ⟨left,right⟩ := f.length b0.raw.inputs
  unfold Core.size
  rw [left,right,eq]
  simp only [Tie.Coding.paint,List.length_map] at held ⊢
  omega

end Direct.Labelled

end DCH.Merger.Physical.PaperReplace
