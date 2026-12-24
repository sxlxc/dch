module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSideSources
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenNamedBase
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardArchive
import Mathlib.Tactic

/-! Live references, splitter representations, and retained guard colors for the enlarged sweep. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open TieBookWrapper (Heap Name)
open scoped Classical
open Start TwoPhaseEngine Refine DisjointCoreTwoPhase DisjointCoreCreate
open Start.Launch (edited oldInner)
open GuardWindowBridge.Schedule (Event)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out} {τ : Params}
  {ss ts ys : List SiteData} {g : Heap}

namespace EnclosedSpan.SweepEdges.SideRun

structure Checked (job : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (ys : List SiteData) : Prop where
  refs : References job.data b ys
  safe : ∀ z ∈ ys, Indexing.Sound z
  locks : ∀ z ∈ ys, GuardLift.Locked τ (edited job τ) z

theorem Checked.normalize (names : References job.data b ss)
    (locked : ∀ z ∈ ss, GuardLift.Locked τ (edited job τ) z)
    (clean : ∀ z ∈ ss, Clean g z)
    (rows : List.Forall₂ Normal.Change ss ts) :
    Checked job τ ts := by
  refine ⟨?_,fun _ m => Indexing.Sound.changed rows m,
    GuardLift.changed rows (fun z m => ⟨locked z m,(clean z m).suspended.2⟩)⟩
  clear locked clean
  induction rows with
  | nil => exact fun _ m => False.elim (by contradiction)
  | cons row _ ih =>
    intro z m
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨_,_,_,rfl,_⟩ := row
      have ref := names _ List.mem_cons_self
      exact ⟨ref.polarity,ref.span,ref.lo,ref.hi,ref.keys⟩
    exact ih (fun _ mv => names _ (.tail _ mv)) z m

theorem Sources.checked (srcs : Sources job τ ys) : Checked job τ ys := by
  induction srcs with
  | nil => exact ⟨fun _ m => by contradiction,fun _ m => by contradiction,fun _ m => by contradiction⟩
  | arc doc =>
    obtain ⟨_,_,_,_,cert,ok,_⟩ := doc.proof
    obtain ⟨_,_,_,_,_,done⟩ := cert.result
    obtain ⟨_,_,_,_,_,_,proof,_⟩ := done.frame
    exact Checked.normalize done.named proof.2.2.1.2 proof.1.clean ok.table
  | anchor doc =>
    obtain ⟨_,_,_,_,done,ok,_⟩ := doc.proof
    obtain ⟨_,_,_,_,_,proof,_⟩ := done.frame
    exact Checked.normalize done.named proof.2.2.1.2 proof.1.clean ok.table
  | append _ _ left right =>
    exact ⟨fun z m => (List.mem_append.mp m).elim (left.refs z) (right.refs z),
      fun z m => (List.mem_append.mp m).elim (left.safe z) (right.safe z),
      fun z m => (List.mem_append.mp m).elim (left.locks z) (right.locks z)⟩

end EnclosedSpan.SweepEdges.SideRun
namespace Block
open EnclosedSpan.SweepEdges.SideRun

variable {a : Start.Enclosed job mid} {elapsed : ℕ} {N : ℕ}
  {events : List Event} {div : Heap}
  {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {r : Frame (3+N)} (q : Routed r y events div initial final s a elapsed work)

theorem extended_rows (old : Boundaries job.x)
    (edit : PerturbedEdit I K b p xs J G flip) (search : Start.Bridge.Searches job events div)
    (extra : ∀ᶠ τ in levels, ∃ sides, Sources job τ sides ∧ ys ⊆ sides ++ q.pass.result.edit) :
    ExtendedRows job q.pass.result.sta ys := by
  obtain ⟨normal,adjust⟩ := SweepNames.initial_names q.pass edit old
  have sound := Indexing.sound_pass q.pass
  obtain ⟨_,_,e,sub⟩ := extra.exists
  refine ⟨normal,fun z m => (List.mem_append.mp (sub m)).elim (e.checked.refs z) (adjust z),?_,?_⟩
  · intro z m
    rcases List.mem_append.mp m with n|n
    · exact sound _ (List.mem_append_left _ n)
    exact (List.mem_append.mp (sub n)).elim (e.checked.safe z)
      (fun k => sound _ (List.mem_append_right _ k))
  filter_upwards [q.selected.passages,extra] with τ present more
  obtain ⟨first,d,_⟩ := present
  obtain ⟨left,right⟩ := q.same_sites d edit search old
  obtain ⟨locked,locked'⟩ := GuardLift.sweep d
  obtain ⟨_,run,kept⟩ := more
  exact ⟨GuardLift.paired left locked,fun z m => (List.mem_append.mp (kept m)).elim
    (run.checked.locks z) (GuardLift.paired right locked' z)⟩

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
