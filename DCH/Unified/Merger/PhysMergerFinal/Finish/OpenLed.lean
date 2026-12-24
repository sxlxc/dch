module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenDuct
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenExchange
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenComfort
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRange
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenFront
import Mathlib.Tactic



@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384
namespace Fuse
open EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}


open DCH.Merger.Physical.PaperReplace.EqualityIndex Reestablish
variable {view : SpliceView} {left right : Point} {read : GuardAccess}
  {other : CandidateTable T} {before : CandidateTable V}
  {core whole : List (HeldSegment S R other)}
  {low high : Option Point}
  {own : SpliceView.AnchorOwners view}
  {w : History.Guarded τ S V T H R us vs view left right own}
  {ps qs ms : List SiteData} {a₀ b₀ : Point} {ll rr : Bool} {c : SpineCore.Columns}

variable {editedRows outRows : List SiteData}


theorem AlignedPieces.west {p q : List SiteData}
    {piece : Choices τ S R before other a₀ b₀ ll rr low high ps qs core whole}
    (ready : AlignedPieces p q piece) :
    (ll = false → p = []) ∧ (ll = true → ∃ a : LowSlot τ S R before other a₀ ps,
        low = none ∨ ∃ e : EdgeEquality T S R, low = some e.point ∧ Replacement τ a.data.start (.equality e) other p) := by
  cases piece with
  | closed => exact ⟨fun _ => ready.1,by simp⟩
  | left a e _ _ _ => exact ⟨by simp,fun _ => ⟨a,.inr ⟨e,rfl,ready.1⟩⟩⟩
  | right => exact ⟨fun _ => ready.1,by simp⟩
  | both a _ e _ _ _ _ => exact ⟨by simp,fun _ => ⟨a,.inr ⟨e,rfl,ready.1⟩⟩⟩
  | joined a _ _ => exact ⟨by simp,fun _ => ⟨a,.inl rfl⟩⟩

end Fuse

namespace Excursion
open EnclosedSpan SweepEdges
open CrossingWire (restrictRows_lookup)
theorem moving_frame (sc : Margin.Scope job)
    (sp : Split sc.recorded.heap sc.ext archive)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) :
    Contains (floorHeap job) sc.recorded.heap := by
  have read (v) (m : v ∈ job.data.all) :
      ∃ idx, TaggedLane.ViewIndex job.ext v idx (TaggedLane.MaskedAt job.x h v) := by
    obtain ⟨d,md⟩ := Ticket.locate m
    exact (job.post.live d v md).2
  let tab : IncidentTable := fun v => if m : v ∈ job.data.all then
      (read v m).choose else .blank 0
  have loc : Retiring.Located job tab := by
    intro v mv
    exact ⟨_,(read v mv).choose_spec,by simp [tab,mv]⟩
  have nd := Indexing.retained_simple actual edit loc
  change (root :: (floorKeys job ++ job.data.both.flatMap SiteData.ids)).Nodup at nd
  intro i v lk
  rw [floorHeap,restrictRows_lookup] at lk
  split at lk
  · rename_i mi
    have off : i ≠ root := fun e => (List.nodup_cons.mp nd).1
      (List.mem_append_left _ (Eq.mp (congrArg (fun n => n ∈ floorKeys job) e) mi))
    rw [sp.eq]
    apply TieBookWrapper.leftRead
    rw [sc.read off (fun m => (List.nodup_append.mp (List.nodup_cons.mp nd).2).2.2 i mi i m rfl),lk]
  contradiction

theorem interval_head {c : Columns} {r t u v : ℝ} {xs ys : List SiteData}
    (nonempty : xs ≠ []) (a : SpineCore.Interval c r t xs)
    (b : SpineCore.Interval c u v (xs ++ ys)) : r = u := by
  cases a with
  | done => contradiction
  | step first _ =>
    rw [List.cons_append] at b
    cases b with
    | step goal _ => exact first.symm.trans goal

theorem head_at {c : Columns} {r t : ℝ} {xs : List SiteData}
    (a : SpineCore.Interval c r t xs) : ∀ z ∈ xs.head?, c.lo z = r := by
  intro z m
  cases a with
  | done => cases m
  | step first _ => cases Option.some.inj m;exact first

end Excursion
end DCH.Unified.Merger.PhysMergerFinal.Finish
