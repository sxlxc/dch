module

public import DCH.Merger.SourceFaceSelect
public import DCH.Merger.Machine.SourceTripleRead
public import DCH.Merger.Machine.ScanLabelLocal
import Mathlib.Tactic

/-! The outgoing edges to refresh on a physical source splice start at the left anchor and at each new shell. No search along either exterior thread is required. -/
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

variable {lo hi : Cell} {prior tail : List Cell} {V : Finset Point}
  {view : SpliceView}

theorem arc_before (arc : Sweep.SourceEdge (pre++lo::mid) u w)
    (ord : sortedCells (pre++lo::mid)) (lt : u.point.1<lo.point.1) :
    Sweep.SourceEdge (pre++lo::tail) u w := by
  induction pre with
  | nil =>
    rcases List.mem_cons.mp arc.members.1 with h|h
    · subst u;exact (lt_irrefl _ lt).elim
    exact (lt.asymm ((List.pairwise_cons.mp ord).1 _ h)).elim
  | cons c pre ih =>
    rcases source_cons arc with ⟨rfl,h⟩|rest
    · refine ⟨[],pre++lo::tail,rfl,?_⟩
      cases pre <;> exact h
    exact (ih rest (List.pairwise_cons.mp ord).2).cons _

theorem arc_after (arc : Sweep.SourceEdge (pre++hi::post) u w)
    (ord : sortedCells (pre++hi::post)) (le : hi.point.1≤u.point.1) :
    Sweep.SourceEdge (prior++hi::post) u w := by
  have base : Sweep.SourceEdge (hi::post) u w := by
    induction pre with
    | nil => exact arc
    | cons c pre ih =>
      obtain ⟨first_,rest⟩ := List.pairwise_cons.mp ord
      rcases source_cons arc with ⟨rfl,_⟩|arc
      · exact ((first_ hi (List.mem_append_right _ List.mem_cons_self)).not_ge le).elim
      exact ih arc rest
  obtain ⟨a,b,eq,link⟩ := base
  exact ⟨prior++a,b,by rw [List.append_assoc,←eq],link⟩

theorem anchor_block (ord : sortedCells (pre++(lo::mid)++hi::post)) (m : u∈pre++(lo::mid)++hi::post) :
    u∈lo::mid ↔ u.point.1∈Ico lo.point.1 hi.point.1 := by
  obtain ⟨left,right,gap⟩ := List.pairwise_append.mp ord
  obtain ⟨_,center,low⟩ := List.pairwise_append.mp left
  refine ⟨fun here => ⟨?_,gap _ (List.mem_append_right _ here) _ List.mem_cons_self⟩,?_⟩
  · rcases List.mem_cons.mp here with rfl|m
    · exact le_rfl
    exact ((List.pairwise_cons.mp center).1 _ m).le
  · intro h
    rcases List.mem_append.mp m with before|after
    · exact (List.mem_append.mp before).resolve_left fun earlier =>
        (low _ earlier _ List.mem_cons_self).not_ge h.1
    rcases List.mem_cons.mp after with rfl|rest
    · exact (lt_irrefl _ h.2).elim
    exact (h.2.asymm ((List.pairwise_cons.mp right).1 _ rest)).elim

theorem anchor_ids (path : Thread heap root (pre++(lo::mid)++hi::post))
    (ord : sortedCells (pre++(lo::mid)++hi::post)) (m : u∈pre++(lo::mid)++hi::post) :
    u.addr∈(lo::mid).map Cell.addr ↔ u.point.1∈Ico lo.point.1 hi.point.1 := by
  rw [←anchor_block ord m]
  constructor
  · intro h
    obtain ⟨v,mv,eq⟩ := List.mem_map.mp h
    have full := List.mem_append_left (hi::post) (List.mem_append_right pre mv)
    exact List.inj_on_of_nodup_map path.unique.tail full m eq ▸ mv
  exact fun h => List.mem_map_of_mem h

end ClipAccess

end DCH.Merger.Physical.PaperReplace
