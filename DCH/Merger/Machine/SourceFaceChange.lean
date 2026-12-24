module

public import DCH.Merger.SourceFaceWrites
public import DCH.Merger.Machine.SourceFaceIndex
public import DCH.Merger.Machine.CreateTapePaste
import Mathlib.Tactic

/-! The recorded buffers specify exactly which old rows to retire. The newly labelled strips specify all insertions. Exterior rows retain their source pointers. -/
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

def priorPoints (js : List Job) :=
  js.flatMap fun j => interiorRows j.lo j.hi j.buf.middle

def newPoints (strips : List Strip) := strips.flatMap Strip.rows

def Covers (Z : Set ℝ) (T : Finset Point) (H : Finset Shortcut) (ps : List Point) :=
  ∀p,p∈ps ↔ p∈ClippedChain T H ∧ p.1∈Z

def Changed (js : List Job) : Set ℝ := {x | ¬OffJobs js x}

theorem prior_points (scan : ∀j∈js,Scanned T H j.lo j.hi j.buf.middle) :
    Covers (Changed js) T H (priorPoints js) := by
  intro q
  constructor
  · intro m
    obtain ⟨j,mj,hit⟩ := List.mem_flatMap.mp m
    obtain ⟨seen,pos⟩ := List.mem_filter.mp hit
    have here := of_decide_eq_true pos
    exact ⟨(scan _ mj _ (Ioo_subset_Ioc_self here)).mp seen,fun away => away j mj here⟩
  · rintro ⟨cq,change⟩
    change ¬OffJobs js q.1 at change
    unfold OffJobs at change
    push Not at change
    obtain ⟨j,mj,pos⟩ := change
    exact List.mem_flatMap.mpr ⟨j,mj,List.mem_filter.mpr
      ⟨(scan _ mj _ (Ioo_subset_Ioc_self pos)).mpr cq,decide_eq_true pos⟩⟩

theorem WrittenAll.new_points (done : WrittenAll xs T N js strips) :
    Covers (Changed js) T N (newPoints strips) := by
  intro q
  constructor
  · intro m
    obtain ⟨w,mw,mq⟩ := List.mem_flatMap.mp m
    obtain ⟨j,mj,read_⟩ := done.inverse mw
    rw [read_.exactRows] at mq
    obtain ⟨yes,pos⟩ := inner_iff.mp mq
    exact ⟨yes,fun off => off _ mj pos⟩
  · rintro ⟨cq,change⟩
    change ¬OffJobs js q.1 at change
    unfold OffJobs at change
    push Not at change
    obtain ⟨j,mj,pos⟩ := change
    obtain ⟨w,mw,read_⟩ := done.member mj
    exact List.mem_flatMap.mpr ⟨w,mw,by rw [read_.exactRows];exact inner_iff.mpr ⟨cq,pos⟩⟩

theorem rewrite_ports (path : Thread heap root xs) (points : xs.map Cell.point=UpperChain T)
    (index : PortIndex xs T H slots)
    (src : ∀p∈UpperChain (discretize T H),NamesAt xs p (get p))
    (dst : ∀p∈UpperChain (discretize T N),NamesAt xs p (after p))
    (before : Covers Z T H ps) (fresh : Covers Z T N ys)
    (stable : ∀p : Point,p.1∉Z → (p∈ClippedChain T H ↔ p∈ClippedChain T N)) :
    PortIndex xs T N (rewritePorts (sourceKey heap root get) (sourceKey heap root after) slots ps ys).ret := by
  intro u w arc lt
  apply rewrite_spec (contact_limit (source_adjacent points arc lt) _)
  intro q
  have pre (v : q∈ClippedChain T H) : sourceKey heap root get q=some u.addr ↔ Contact u.point w.point q := by
    apply sourceKey_iff path (source_order points) arc lt
    apply src
    simpa only [mem_upperChain,upperVertices,discretize_exact,ClippedChain] using v
  have post (v : q∈ClippedChain T N) : sourceKey heap root after q=some u.addr ↔ Contact u.point w.point q := by
    apply sourceKey_iff path (source_order points) arc lt
    apply dst
    simpa only [mem_upperChain,upperVertices,discretize_exact,ClippedChain] using v
  rw [index _ _ arc lt,before q,fresh q]
  have frame := stable q
  tauto

end ClipAccess

end DCH.Merger.Physical.PaperReplace
