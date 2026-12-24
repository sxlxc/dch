module

public import DCH.Merger.SourceFaceWrites
public import DCH.Merger.Machine.SourceFaceChange
public import DCH.Merger.Machine.CreateTapeCharge
import Mathlib.Tactic

/-! Traverse the returned row and tag streams together, using each tag directly. The field projection through `after` appears only in the proof. -/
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

def stamp (heap : Storage) (root : ℕ) (slots : SourceFace.Slots) :
    List (Point × EdgeNames) → TimeM ℕ SourceFace.Slots
  | [] => do
    TimeM.tick 1
    pure slots
  | (v,name)::vs => do
    TimeM.tick 96
    let address := sourceKey heap root (fun _ => name)
    stamp heap root (setPort address true v slots) vs

def labelled (strips : List Strip) := strips.flatMap fun w => w.rows.zip w.tags

theorem stamp_exact (heap : Storage) (root : ℕ) (get : Point → EdgeNames)
    (slots : SourceFace.Slots) (ps : List Point) :
    stamp heap root slots (ps.zip (ps.map get))=
      SourceFace.edit (sourceKey heap root get) true slots ps := by
  induction ps generalizing slots with
  | nil => rfl
  | cons p ps ih =>
    have same : setPort (sourceKey heap root (fun _ => get p)) true p slots=
        setPort (sourceKey heap root get) true p slots := by unfold setPort; rfl
    simp only [List.map_cons,List.zip_cons_cons,stamp,SourceFace.edit,same,ih]

theorem label_eq (written : ∀w∈strips,w.rows.map after=w.tags) :
    labelled strips=(newPoints strips).zip ((newPoints strips).map after) := by
  induction strips with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp written
    have eq := ih tail
    simp only [labelled,newPoints,List.flatMap_cons,List.map_append,←head] at eq ⊢
    rw [eq,List.zip_append (by simp)]

def readCount (js : List Job) := (js.map (fun j => j.buf.middle.length)).sum

def writePorts (heap : Storage) (root : ℕ) (get : Point → EdgeNames)
    (slots : SourceFace.Slots) (js : List Job) (strips : List Strip) : TimeM ℕ SourceFace.Slots := do
  TimeM.tick (16*readCount js+12*js.length+1)
  let cleared ← SourceFace.edit (sourceKey heap root get) false slots (priorPoints js)
  TimeM.tick (18*(newPoints strips).length+12*strips.length+1)
  stamp heap root cleared (labelled strips)

theorem prior_length (js : List Job) : (priorPoints js).length≤readCount js := by
  induction js with
  | nil => simp [priorPoints,readCount]
  | cons j js ih =>
    change (interiorRows j.lo j.hi j.buf.middle++priorPoints js).length≤j.buf.middle.length+readCount js
    rw [List.length_append]
    exact Nat.add_le_add (List.length_filter_le ..) ih

theorem Pasted.refresh (pasted : Pasted xs T H N get after js strips)
    (path : Thread heap root xs) (points : xs.map Cell.point=UpperChain T)
    (index : PortIndex xs T H slots)
    (src : ∀p∈UpperChain (discretize T H),NamesAt xs p (get p))
    (scan : ∀j∈js,Scanned T H j.lo j.hi j.buf.middle) :
    let out := writePorts heap root get slots js strips
    PortIndex xs T N out.ret ∧
    out.time≤112*readCount js+114*(newPoints strips).length+24*js.length+4 := by
  have exact_ := rewrite_ports path points index src pasted.ready (prior_points scan)
    pasted.positions.new_points (fun v h => pasted.boundary _ (not_not.mp h) v rfl)
  have eq := label_eq pasted.fields.2
  have len := List.Forall₂.length_eq pasted.positions
  simp only [writePorts,eq,stamp_exact,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,edit_time]
  refine ⟨exact_,?_⟩
  have := prior_length js
  omega

end ClipAccess

end DCH.Merger.Physical.PaperReplace
