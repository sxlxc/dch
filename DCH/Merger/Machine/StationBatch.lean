module

public import DCH.Merger.Machine.StationBuffers
import Mathlib.Tactic

/-! Obtain the ordered stream of all reverse pin writes from
the buffers and the actual redraw of the clipped list. Charge both
the concatenation and the later pass over every resulting row. -/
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

variable {after : Point → EdgeNames}

open Stations ReversePatch.Spine
variable {jobs : List Job} {j k : Job} {strip : Strip}

def bands : List Job → List Strip → TimeM ℕ (List Point)
  | j::js,s::ss => do
    let rows ← oneBand j s
    let rest ← bands js ss
    TimeM.tick (8*rows.length+8)
    return rows++rest
  | _,_ => do TimeM.tick 2; return []

def OnJobs (js : List Job) (x : ℝ) := ∃j∈js,x∈Icc j.lo j.hi

theorem bands_ok (written : WrittenAll xs T N js strips) (order : OrderedJobs js)
    (valid : ∀j∈js,j.Valid S T H E Z)
    (agree : ∀j∈js,∀p : Point,p.1∈Icc j.lo j.hi → p.1∉Ioo j.lo j.hi →
      (p∈ClippedChain T H ↔ p∈ClippedChain T N)) :
    Ascending (bands js strips).ret ∧ ∀p,p∈(bands js strips).ret ↔
      p∈ClippedChain T N ∧ OnJobs js p.1 := by
  unfold WrittenAll at written
  induction written with
  | nil => simp [bands,Ascending,OnJobs]
  | @cons j s js ss here tail ih =>
    obtain ⟨before,later⟩ := List.pairwise_cons.mp order
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp valid
    obtain ⟨edge,further⟩ := List.forall_mem_cons.mp agree
    obtain ⟨first,key⟩ := oneBand_ok one here edge
    obtain ⟨last,keys⟩ := ih later rest further
    simp only [bands,TimeM.ret_bind,TimeM.ret_pure]
    constructor
    · refine List.pairwise_append.mpr ⟨first,last,?_⟩
      intro p m q n
      obtain ⟨k,t,pos⟩ := ((keys _).mp n).2
      exact ((key _).mp m).2.2.trans ((before k t).trans pos.1)
    · intro p
      simp only [List.mem_append,key,keys,OnJobs,List.mem_cons,or_and_right,
        exists_or,exists_eq_left]
      tauto

theorem Pasted.bands (done : Pasted xs T H N get after js strips)
    (valid : ∀j∈js,j.Valid S T H E Z) :
    Ascending (bands js strips).ret ∧ ∀p,p∈(bands js strips).ret ↔
      p∈ClippedChain T N ∧ OnJobs js p.1 := by
  refine bands_ok done.positions done.order valid ?_
  intro j m p pos atEdge
  exact done.boundary p.1 (end_off done.order m pos atEdge) p rfl

theorem oneBand_size (j : Job) (p : CutPatch) :
    let out := writeJob heap root get j p
    let z := oneBand j out.ret
    z.time+32*z.ret.length+8 ≤ 8*out.time := by
  let out := writeJob heap root get j p
  have bound : 16*j.buf.middle.length+32*out.ret.rows.length+42 ≤ out.time := by
    simp only [out,writeJob,redraw,TimeM.time_bind,TimeM.time_tick,TimeM.ret_bind,
      TimeM.ret_pure,TimeM.time_pure]
    omega
  have size := collect_length j.buf out.ret.rows j.lo j.lo j.hi j.hi
  have t : (oneBand j out.ret).time=36*j.buf.middle.length+12*out.ret.rows.length+48 := by
    simp [oneBand,collectRows]
  change (oneBand j out.ret).time+32*(oneBand j out.ret).ret.length+8 ≤ 8*out.time
  rw [t]
  unfold oneBand
  omega

theorem bands_size (heap : Storage) (root : ℕ) (get : Point → EdgeNames)
    (js : List Job) (patches : List CutPatch) :
    let draw := writeJobs heap root get js patches
    let out := bands js draw.ret
    out.time + 24*out.ret.length ≤ 8*draw.time := by
  induction js generalizing patches with
  | nil => simp [writeJobs,bands]
  | cons j js ih =>
    cases patches with
    | nil => simp [writeJobs,bands]
    | cons p ps =>
      have first := oneBand_size (heap:=heap) (root:=root) (get:=get) j p
      have tail := ih ps
      simp only [writeJobs,bands,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_tick,
        TimeM.time_pure,List.length_append]
      omega

end ClipAccess
end DCH.Merger.Physical.PaperReplace
