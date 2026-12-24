module

public import DCH.Merger.SourceFaceWrites
public import DCH.Merger.Machine.CreateTapeLabels
public import DCH.Merger.Machine.ReverseCrossRegistry
import Mathlib.Tactic

/-! Follow a clipped row's source label, validate contact on the actual outgoing edge, and return the address of its left shell. The rightmost source column has no such edge. -/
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

def contactAt (heap : Storage) (p : Point) (i : ℕ) : Option ℕ := do
  let u ← payloadAt heap i
  let j ← follow heap i 1
  let w ← payloadAt heap j
  if Contact u w p then some i else none

def sourceKey (heap : Storage) (root : ℕ) (get : Point → EdgeNames) (p : Point) : Option ℕ := do
  let last ← follow heap root 8
  let q ← payloadAt heap last
  if q.1≤p.1 then none
  else
    let (i,_) ← get p
    contactAt heap p i

theorem probe_label (h : sourceKey heap root get p=some i) :
    contactAt heap p i=some i := by
  unfold sourceKey at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  obtain ⟨⟨k,l⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  change contactAt heap p k=some i at h
  have h' := h
  unfold contactAt at h'
  obtain ⟨_,_,h'⟩ := Option.bind_eq_some_iff.mp h'
  obtain ⟨_,_,h'⟩ := Option.bind_eq_some_iff.mp h'
  obtain ⟨_,_,h'⟩ := Option.bind_eq_some_iff.mp h'
  split at h'
  · exact Option.some.inj h' ▸ h
  · cases h'

theorem real_next (path : Thread heap root xs) (arc : Sweep.SourceEdge xs u w)
    (lt : u.point.1<w.point.1) : follow heap u.addr 1=some w.addr := by
  obtain ⟨pre,tail,split,rfl⟩ := arc
  rw [next_at path split]
  cases tail with
  | nil => exact (lt_irrefl _ lt).elim
  | cons => rfl

theorem contactAt_iff (path : Thread heap root xs) (arc : Sweep.SourceEdge xs u w)
    (lt : u.point.1<w.point.1) :
    contactAt heap p u.addr=some u.addr ↔ Contact u.point w.point p := by
  have left := payload_at (Chain.hasPayload path.cells arc.members.1)
  have right := payload_at (Chain.hasPayload path.cells arc.members.2)
  simp [contactAt,left,real_next path arc lt,right]

theorem sourceKey_iff (path : Thread heap root xs) (ord : sortedCells xs)
    (arc : Sweep.SourceEdge xs u w) (lt : u.point.1<w.point.1)
    (names : NamesAt xs p (get p)) :
    sourceKey heap root get p=some u.addr ↔ Contact u.point w.point p := by
  constructor
  · exact fun h => (contactAt_iff path arc lt).mp (probe_label h)
  intro hit
  obtain ⟨z,last,hi⟩ := last_bound ord arc.members.2
  obtain ⟨end_,value⟩ := last_at path last
  have before := (hit.1.2.trans_le hi).not_ge
  simp [sourceKey,end_,value,before,names u w arc hit.1,namesOf,(contactAt_iff path arc lt).mpr hit]

theorem terminal_skip (path : Thread heap root xs) (end_ : xs.getLast?=some u)
    (hi : u.point.1≤p.1) : sourceKey heap root get p=none := by
  obtain ⟨ptr,data⟩ := last_at path end_
  simp [sourceKey,ptr,data,hi]

end ClipAccess

end DCH.Merger.Physical.PaperReplace
