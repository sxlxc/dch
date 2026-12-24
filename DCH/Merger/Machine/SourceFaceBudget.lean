module

public import DCH.Merger.SourceFaceWrites
public import DCH.Merger.Machine.SourceFaceBatch
import Mathlib.Tactic

/-! Relate the number of source ports touched to the cost of the very reconstruction which produced their new clipped rows. -/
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

open MarkerGap
open ShortcutGuardScan (Ordered CutHits)
variable {links : CutGuard → ShortcutRuns.Links} {fetch : CutGuard → Point → EdgeNames}

variable {S : Finset Point} {E : Finset Point} {Z : Set ℝ} {a b x : ℝ} {gs : List (MarkerGap S T H)}
  {l cs r fresh : List CutGuard} {o : CreateShortcuts.Result} {edge current : Fields}
  {job : Job} {patch : CutPatch} {N : Finset Shortcut}
open Tape

variable {js : List Job} {strips : List Strip} {ps' : List CutPatch}

open SourceFace
variable {slots : SourceFace.Slots} {after : Point → EdgeNames}

theorem write_one_size (heap : Storage) (root : ℕ) (get : Point → EdgeNames)
    (j : Job) (p : CutPatch) :
    let out := writeJob heap root get j p
    16*j.buf.middle.length+32*out.ret.rows.length+42≤out.time := by
  simp only [writeJob,redraw,TimeM.time_bind,TimeM.time_tick,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_pure]
  omega

theorem write_all_size (heap : Storage) (root : ℕ) (get : Point → EdgeNames)
    (align : js.length=ps'.length) :
    let out := writeJobs heap root get js ps'
    16*readCount js+32*(newPoints out.ret).length+52*js.length+1≤out.time := by
  induction js generalizing ps' with
  | nil =>
    cases ps'
    · simp [writeJobs,readCount,newPoints]
    · simp at align
  | cons j js ih =>
    cases ps' with
    | nil => simp at align
    | cons p ps =>
      have tail := ih (ps':=ps) (Nat.succ.inj align)
      have one := write_one_size heap root get j p
      simp only [writeJobs,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,
        readCount,newPoints,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,List.length_cons] at tail ⊢
      omega

theorem Pasted.write_ports (pasted : Pasted xs T H N get after js (writeJobs heap root get js ps').ret)
    (align : js.length=ps'.length)
    (path : Thread heap root xs) (points : xs.map Cell.point=UpperChain T)
    (index : PortIndex xs T H slots)
    (src : ∀p∈UpperChain (discretize T H),NamesAt xs p (get p))
    (scan : ∀j∈js,Scanned T H j.lo j.hi j.buf.middle) :
    let changed := writeJobs heap root get js ps'
    let out := writePorts heap root get slots js changed.ret
    PortIndex xs T N out.ret ∧ out.time≤7*changed.time := by
  obtain ⟨ready,paid⟩ := pasted.refresh path points index src scan
  have cap := write_all_size heap root get align
  exact ⟨ready,by omega⟩

end ClipAccess

end DCH.Merger.Physical.PaperReplace
