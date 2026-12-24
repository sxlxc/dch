module

public import DCH.Merger.SourceFaceSelect
public import DCH.Merger.Machine.SourceTripleRead
public import DCH.Merger.Machine.ReplaceEntryClip
import Mathlib.Tactic

/-! Decode an owner packet into the three local marks and the clipped predecessor. No search through hidden source vertices is used. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Cslib.Algorithms.Lean
open Set ApplyShortcuts ShortcutRuns
open scoped Classical


namespace ClipAccess
variable {heap : Storage} {root : ℕ} {xs pre post mid : List Cell} {u w : Cell}
  {p : Point} {get : Point → EdgeNames} {T : Finset Point} {H : Finset Shortcut}
  {old : List CutGuard} {g : CutGuard}

open CreateShortcuts
variable {labels : List EdgeNames} {ps ys : List Point} {K : Finset Shortcut}

open SourceFace
variable {slots : SourceFace.Slots} {i : ℕ} {aux : ReverseFingers}

variable {m : Cell} {edge : Point → Option CutGuard}

structure Decode where
  left : MarkedVertex
  center : MarkedVertex
  right : MarkedVertex
  pred : Point

def markOf (p : Point) (g : Option CutGuard) : MarkedVertex :=
  ⟨p,g.map CutGuard.cut⟩

def predOf (p : Point) : Option CutGuard → Point
  | none => p
  | some g => facePoint g.cut (if p.1<g.hi then g.lo else g.hi)

def Owners.decode (o : Owners) (l p r : Point) : Decode :=
  ⟨markOf l o.left,markOf p o.center,markOf r o.right,predOf p o.center⟩

def decodeOwners (slots : SourceFace.Slots) (edge : Point → Option CutGuard) (u m w : Cell) :
    TimeM ℕ (Option Decode) := do
  let owners ← readOwners slots edge u m w
  TimeM.tick 24
  return owners.map fun o => o.decode u.point m.point w.point

theorem decode_cost (slots : SourceFace.Slots) (edge : Point → Option CutGuard) (u m w : Cell) :
    (decodeOwners slots edge u m w).time≤624 := by
  simp only [decodeOwners,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure]
  have bound := read_cost slots edge u m w
  omega

variable {fetch : Shortcut → CutGuard} {v : MarkedVertex}

theorem decode_one (index : Extents T H old) (reads : ShortcutExtentRepair.Addressed old fetch)
    (ok : v.Valid H) :
    markOf v.p (v.owner.map fetch)=v ∧ predOf v.p (v.owner.map fetch)=predecessorOf v fetch := by
  cases h : v.owner with
  | none =>
    simp only [markOf,Option.map_none,predOf,predecessorOf,h,and_true]
    exact congrArg (MarkedVertex.mk v.p) h.symm
  | some k =>
    obtain ⟨j,mem,rfl⟩ := (index.members k).mp ((ok k).mp h).1
    simp only [markOf,Option.map_some,predOf,predecessorOf,h,reads _ mem,and_true]
    exact congrArg (MarkedVertex.mk v.p) h.symm

theorem Triple.decode (tr : Triple xs T u m w) (index : Extents T H old)
    (stored : PortIndex xs T H slots) (inc : Incidences old edge)
    (reads : ShortcutExtentRepair.Addressed old fetch)
    {l p r : MarkedVertex} (ml : l.p=u.point) (mp : p.p=m.point) (mr : r.p=w.point)
    (vl : l.Valid H) (vp : p.Valid H) (vr : r.Valid H) :
    let out := decodeOwners slots edge u m w
    (out.ret=none ↔ ∃g∈old,g.lo<u.point.1 ∧ w.point.1<g.hi) ∧
    (∀data,out.ret=some data → data=⟨l,p,r,predecessorOf p fetch⟩) := by
  simp only [decodeOwners,TimeM.ret_bind,TimeM.ret_pure,Option.map_eq_none_iff]
  refine ⟨tr.blank index stored,?_⟩
  intro data eq
  obtain ⟨o,h,rfl⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨a,b,c⟩ := tr.matched index stored inc reads h ml mp mr vl vp vr
  simp only [Owners.decode,a,b,c,←ml,←mp,←mr,(decode_one index reads vl).1,
    (decode_one index reads vp).1,(decode_one index reads vr).1,(decode_one index reads vp).2]

end ClipAccess

end DCH.Merger.Physical.PaperReplace
