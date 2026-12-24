module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenArchive
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceSlice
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
set_option maxHeartbeats 260000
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

namespace Block
open DisjointCoreCreate Relabel Assemble
open EnclosedSpan

variable {r₀ : Frame (3+N)} {q : Routed r₀ y events div initial final s a elapsed work}
  {ctx : Context q} {c : Records q ctx} {ids : List ℕ} {rim : List Loc} {g k : Heap}
  {us vs left right : List SiteData} {l r : Bool}

open Border.Sequence
variable {leading trailing : List SiteData}

/-- The expanded thread interleaves the original sweep in its recorded order
and includes the newly solved portions before and after that sweep. -/
def expandedSlice (q : Routed r₀ y events div initial final s a elapsed work)
    (us leading trailing vs : List SiteData) : Slice SiteData :=
  ⟨us.map (Incident.site (relabel q)),
   (leading ++ q.pass.result.fresh.map Prod.snd ++ trailing).map (Incident.site (relabel q)),
   vs.map (Incident.site (relabel q))⟩

namespace Expanded
local notation "current" => result q c ids g (Outlook.side us) (Outlook.side vs) rim
local notation "thread" => expandedSlice q us leading trailing vs
variable (exp : Expanded q ctx us left right vs l r)
  (rows : ctx.rows = leading ++ revised q ++ trailing)

include exp rows

theorem projectionAt (old : Boundaries job.x) (edit : PerturbedEdit I K b p xs J G flip)
    (d : Bool) :
    Border.Sequence.lane d (thread).mid = Indexing.refresh (relabel q) (freshAt q ctx d) := by
  have label := labelled q.pass edit old
  have one := Border.Sequence.projection label false
  have two := Border.Sequence.projection label true
  rw [q.pass.result.weave.1.2.1] at one
  rw [q.pass.result.weave.1.2.2] at two
  have before : ∀ z ∈ leading, z.polarity = b :=
    fun z m => (exp.valid.extra.changed z (by rw [rows];simp [m])).polarity
  have after : ∀ z ∈ trailing, z.polarity = b :=
    fun z m => (exp.valid.extra.changed z (by rw [rows];simp [m])).polarity
  have split (ls rs : List SiteData) : Border.Sequence.lane d (ls ++ rs) = Border.Sequence.lane d ls ++ Border.Sequence.lane d rs :=
    List.filter_append ..
  dsimp only [expandedSlice]
  rw [filter_map,split,split]
  by_cases eq : d = b
  · subst d
    have lo : Border.Sequence.lane b leading = leading := List.filter_eq_self.mpr fun _ m => beq_iff_eq.mpr (before _ m)
    have hi : Border.Sequence.lane b trailing = trailing := List.filter_eq_self.mpr fun _ m => beq_iff_eq.mpr (after _ m)
    change Border.Sequence.lane b _ = _ at two
    rw [lo,hi,two,freshAt,plainSide,ite_eq_left rfl,rows]
    rfl
  have other : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  have lo : Border.Sequence.lane d leading = [] := List.filter_eq_nil_iff.mpr (fun _ m => by simp [before _ m,Ne.symm eq])
  have hi : Border.Sequence.lane d trailing = [] := List.filter_eq_nil_iff.mpr (fun _ m => by simp [after _ m,Ne.symm eq])
  rw [lo,hi,List.nil_append,List.append_nil,freshAt,plainSide,ite_eq_right eq,other]
  exact congrArg (Indexing.refresh (relabel q)) one
theorem serial (old : Boundaries job.x) (edit : PerturbedEdit I K b p xs J G flip)
    (alloc : Alloc q c k ids) (d : Bool) :
    History.plain (current) d =
      Border.Sequence.lane d (thread).full := by
  rw [plainAt q c _ _ _ _ _ alloc d (exp.outside.outside d)]
  have join (l r : List SiteData) : Border.Sequence.lane d (l ++ r) = Border.Sequence.lane d l ++ Border.Sequence.lane d r :=
    List.filter_append ..
  simp only [Slice.full,join,exp.projectionAt rows old edit,streamAt,Indexing.refresh,List.map_append]
  dsimp only [expandedSlice]
  rw [filter_map,filter_map]
  rfl

theorem members (old : Boundaries job.x) (edit : PerturbedEdit I K b p xs J G flip)
    (alloc : Alloc q c k ids) :
    let x := current
    (thread).full ⊆ x.both ∧ ∀ z ∈ x.both, z.owner = none → z ∈ (thread).full := by
  intro x
  have belongs (d) : (Border.Sequence.lane d (thread).full).Perm (DisjointCoreCreate.Archive.ordinary (x.archive d)) :=
    (exp.serial (g:=g) (rim:=rim) rows old edit alloc d) ▸ Outlook.perm_plain x d
  constructor
  · intro z m
    have mem := (belongs z.polarity).subset (List.mem_filter.mpr ⟨m,by simp⟩)
    have incl := (List.mem_filter.mp mem).1
    cases e : z.polarity <;> rw [e] at incl <;> simp [Data.both,incl]
  intro z m free
  have aux (d) (u : z ∈ x.archive d) : z ∈ (thread).full :=
    (List.mem_filter.mp ((belongs d).symm.subset (List.mem_filter.mpr ⟨u,by simp [free]⟩))).1
  exact (List.mem_append.mp m).elim (aux false) (aux true)

theorem spine_plan (old : Boundaries job.x) (edit : PerturbedEdit I K b p xs J G flip)
    (alloc : Alloc q c k ids) {base full : Heap} (ov : SpineOverlay current base full)
    (ord : spine current = (thread).full) (cross : ArchiveNames.Crossings current) :
    ∀ᶠ t in levels, Fuse.Planned t (painted t J G) job.x current (Fuse.jobs (thread).mid) := by
  refine exp.plan alloc edit ov (ps:=(thread).pre) (qs:=(thread).post)
    (ord.trans (List.append_assoc ..).symm) ?_ ?_ cross
  · simpa only [Outlook.side,Border.Sequence.lane,freshAt,plainSide,Bool.not_eq_self,ite_false] using exp.projectionAt rows old edit (!b)
  · simpa only [Outlook.side,Border.Sequence.lane,freshAt,plainSide,ite_true] using exp.projectionAt rows old edit b

end Expanded
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
