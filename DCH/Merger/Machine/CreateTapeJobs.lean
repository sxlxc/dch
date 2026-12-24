module

public import DCH.Merger.CreateTapeCoverage
public import DCH.Merger.Machine.CreateTapeJob
import Mathlib.Tactic

/-! Walk the list of buffers and the list of patches returned by the actual shortcut update in lockstep. Charge one pass over both lists and the work spent on every interval. -/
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

def writeJobs (heap : Storage) (root : ℕ) (get : Point → EdgeNames) :
    List Job → List CutPatch → TimeM ℕ (List Strip)
  | j::js,p::ps => do
    let strip ← writeJob heap root get j p
    let tail ← writeJobs heap root get js ps
    TimeM.tick 10
    pure (strip::tail)
  | _,_ => do
    TimeM.tick 1
    pure []

def WrittenAll (xs : List Cell) (T : Finset Point) (N : Finset Shortcut)
    (js : List Job) (strips : List Strip) : Prop :=
  List.Forall₂ (fun (j : Job) => Written xs T N j.lo j.hi) js strips

theorem Reader.write_all (data : Reader xs heap root T H old get)
    (cover : ∀j∈js,CoversCuts T H j.lo j.hi Z) (ok : ∀j∈js,j.Valid S T H E Z)
    (aligned : List.Forall₂ (fun j p => Job.ProtectedBy S T H N E Z old j p)
      js (changes edge (samples heap root get) js).ret.1) :
    let cuts := changes edge (samples heap root get) js
    let out := writeJobs heap root get js cuts.ret.1
    WrittenAll xs T N js out.ret ∧ out.time≤104*cuts.time := by
  induction js with
  | nil =>
    simp only [CreateShortcuts.changes,writeJobs,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure]
    exact ⟨.nil,by decide⟩
  | cons j js ih =>
    obtain ⟨cov,more⟩ := List.forall_mem_cons.mp cover
    obtain ⟨valid,tail⟩ := List.forall_mem_cons.mp ok
    simp only [CreateShortcuts.changes,TimeM.ret_bind,TimeM.ret_pure,List.forall₂_cons] at aligned
    obtain ⟨res,bill⟩ := data.write_one cov valid aligned.1
    obtain ⟨written,charge⟩ := ih more tail aligned.2
    have paid := patch_bill j edge (changes edge (samples heap root get) js).ret.2 heap root get bill
    simp only [CreateShortcuts.changes,TimeM.ret_bind,TimeM.ret_pure,writeJobs,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure]
    refine ⟨.cons res written,?_⟩
    unfold writeJob
    omega

theorem WrittenAll.member (done : WrittenAll xs T N js strips) (mem : job∈js) :
    ∃w∈strips,Written xs T N job.lo job.hi w := by
  unfold WrittenAll at done
  induction done with
  | nil => cases mem
  | @cons j z js zs here _ ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨z,List.mem_cons_self,here⟩
    obtain ⟨v,mv,read⟩ := ih m
    exact ⟨v,List.mem_cons_of_mem z mv,read⟩

end ClipAccess

end DCH.Merger.Physical.PaperReplace
