module

public import DCH.Merger.SourceFaceSelect
public import DCH.Merger.AppliedClipStitch
public import DCH.Merger.Machine.SourceEdgeClear
import Mathlib.Tactic

/-! Reinstall the changed half-open run of outgoing ports directly from the labelled center emitted by Apply Shortcuts. -/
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

def patchPorts (heap : Storage) (root : ℕ) (get : Point → EdgeNames) (lo hi : Cell) (mid : List Cell)
    (slots : SourceFace.Slots) (ps : List Point) : TimeM ℕ SourceFace.Slots := do
  let fresh ← clearShells slots (lo::mid)
  TimeM.tick (12*ps.length+4)
  SourceFace.edit (sourceKey heap root get) true fresh (ps.filter fun p => decide (p.1<hi.point.1))

theorem patch_time (heap : Storage) (root : ℕ) (get : Point → EdgeNames) (lo hi : Cell) (mid : List Cell)
    (slots : SourceFace.Slots) (ps : List Point) :
    (patchPorts heap root get lo hi mid slots ps).time≤8*mid.length+108*ps.length+14 := by
  have len : (ps.filter fun p => decide (p.1<hi.point.1)).length≤ps.length := List.length_filter_le ..
  simp only [patchPorts,TimeM.time_bind,TimeM.time_tick,clear_time,edit_time,List.length_cons]
  omega

theorem ShellEdit.write (h : ShellEdit view V T was xs lo hi mid)
    (path : Thread heap root xs) (index : PortIndex was V H slots)
    (src : ∀p∈UpperChain (discretize T H),NamesAt xs p (get p))
    (rows : ps=centerPart (UpperChain (discretize T H)) lo.point.1 hi.point.1) :
    PortIndex xs T H (patchPorts heap root get lo hi mid slots ps).ret := by
  intro u w arc lt p
  let f := sourceKey heap root get
  let points := ps.filter fun z => decide (z.1<hi.point.1)
  have mem (v : Point) : v∈points ↔ v∈ClippedChain T H ∧ v.1∈Ico lo.point.1 hi.point.1 := by
    simp only [points,rows,centerPart,List.mem_filter,decide_eq_true_eq,mem_upperChain,upperVertices,
      discretize_exact,ClippedChain,mem_Ico,mem_Icc]
    exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,h.2.2.le⟩,h.2.2⟩⟩
  have key (v : Point) (m : v∈ClippedChain T H) : f v=some u.addr ↔ Contact u.point w.point v := by
    refine sourceKey_iff path (source_order h.after) arc lt (src _ ?_)
    rw [mem_upperChain,upperVertices,discretize_exact];exact m
  have before := h.cleared path index arc lt
  have limit := contact_limit (source_adjacent h.after arc lt) H
  have result := insert_spec (f:=f) (k:=u.addr) (ps:=points) limit
    (fun _ m => ((before _).mp m).1)
    (fun v mv eq => ⟨((mem _).mp mv).1,(key v ((mem _).mp mv).1).mp eq⟩) p
  refine result.trans ?_
  rw [before,mem]
  constructor
  · rintro (⟨yes,_⟩|⟨⟨yes,_⟩,eq⟩)
    · exact yes
    · exact ⟨yes,(key _ yes).mp eq⟩
  rintro ⟨yes,on_⟩
  by_cases at_ : p.1∈Ico lo.point.1 hi.point.1
  · exact .inr ⟨⟨yes,at_⟩,(key _ yes).mpr on_⟩
  · exact .inl ⟨⟨yes,on_⟩,at_⟩

end ClipAccess

end DCH.Merger.Physical.PaperReplace
