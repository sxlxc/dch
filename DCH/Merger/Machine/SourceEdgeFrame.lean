module

public import DCH.Merger.SourceFaceSelect
public import DCH.Merger.AppliedClipStitch
public import DCH.Merger.Machine.SourceEdgePatch
import Mathlib.Tactic

/-! Preserve the port contents of every retained exterior source edge, including the outgoing edge at the shared right anchor. -/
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

variable {was : List Cell}

structure ShellEdit (view : SpliceView) (V T : Finset Point)
    (was xs : List Cell) (lo hi : Cell) (mid : List Cell) : Prop where
  before : was.map Cell.point=UpperChain V
  after : xs.map Cell.point=UpperChain T
  change : ∃pre post old,was=pre++(lo::old)++hi::post ∧ xs=pre++(lo::mid)++hi::post
  valid : view.Valid V T
  left : view.leftEnd=some lo.point
  right : view.rightEnd=some hi.point

variable {edit : ShellEdit view V T was xs lo hi mid}

theorem ShellEdit.bounds (h : ShellEdit view V T was xs lo hi mid)
    (arc : Sweep.SourceEdge xs u w) (lt : u.point.1<w.point.1)
    (p : Point) (contact : Contact u.point w.point p) :
    p.1∈Ico lo.point.1 hi.point.1 ↔ u.point.1∈Ico lo.point.1 hi.point.1 := by
  have adj := source_adjacent h.after arc lt
  have side (z : Cell) (m : z∈xs) : u.point.1<z.point.1 ↔ p.1<z.point.1 := by
    have mem : z.point∈upperVertices T := by
      rw [←mem_upperChain,←h.after]
      exact List.mem_map_of_mem m
    exact ⟨fun less => contact.1.2.trans_le (adj.2.2.2 z.point mem less),contact.1.1.trans_lt⟩
  obtain ⟨pre,post,_,_,eq⟩ := h.change
  have left := side lo (by rw [eq];simp)
  have right := side hi (by rw [eq];simp)
  simp only [mem_Ico,←right,←not_lt,←left]

theorem ShellEdit.previous (h : ShellEdit view V T was xs lo hi mid)
    (arc : Sweep.SourceEdge xs u w) (off : u.point.1∉Ico lo.point.1 hi.point.1) :
    Sweep.SourceEdge was u w := by
  have ord := source_order h.after
  obtain ⟨pre,post,old,before,after⟩ := h.change
  rw [after] at ord arc
  rw [before]
  rcases lt_or_ge u.point.1 lo.point.1 with low|high
  · rw [List.append_assoc] at ord arc ⊢
    exact arc_before arc ord low
  · exact arc_after arc ord (le_of_not_gt (fun x => off ⟨high,x⟩))

theorem ShellEdit.exterior (h : ShellEdit view V T was xs lo hi mid) (arc : Sweep.SourceEdge xs u w)
    (lt : u.point.1<w.point.1) (off : u.point.1∉Ico lo.point.1 hi.point.1) (hit : Contact u.point w.point p) :
    p∈ClippedChain V H ↔ p∈ClippedChain T H := by
  have outside_ := mt (h.bounds arc lt p hit).mp off
  rcases lt_or_ge p.1 lo.point.1 with low|high
  · exact h.valid.outside_vertex H (.inl ⟨_,h.left,low⟩)
  have at_ := le_of_not_gt (fun less => outside_ ⟨high,less⟩)
  rcases at_.eq_or_lt with eq|late
  · have hiMem : hi.point∈upperVertices T := by
      obtain ⟨_,_,_,_,after⟩ := h.change
      rw [←mem_upperChain,←h.after,after];simp
    have x := hit.1.1.antisymm (le_of_not_gt (fun low =>
      hit.1.2.not_ge (((source_adjacent h.after arc lt).2.2.2 _ hiMem (low.trans_eq eq.symm)).trans_eq eq)))
    have same : p=u.point := Prod.ext x.symm (by rw [hit.2,←x];simp [edgeHeight])
    subst p
    exact ⟨fun m => real_mem (source_adjacent h.after arc lt).1 (mem_clippedRegion.mp m.1).2,
      fun m => real_mem (source_adjacent h.before (h.previous arc off) lt).1 (mem_clippedRegion.mp m.1).2⟩
  exact h.valid.outside_vertex H (.inr ⟨_,h.right,late⟩)

end ClipAccess

end DCH.Merger.Physical.PaperReplace
