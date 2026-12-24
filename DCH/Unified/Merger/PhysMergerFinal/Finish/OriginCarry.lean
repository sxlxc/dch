module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerLedger
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OriginSurvey
import Mathlib.Tactic

/-! Origin fields agree with the carried part of the archive immediately before the two indexing passes. -/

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

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Block.Context q} {c : Block.Records q ctx}
namespace Body
variable (a' : Body q c)


variable {placed : Heap} {u' : Name} {w : SpineBack.Window} {k : ℕ}
open IndexedHull (before_poke)
open DisjointCoreCreate.Incident (Read)
open SpineCore.Init.Ends

open DisjointCoreCreate
open DisjointCoreFront

structure Ledger (tab : IncidentTable) : Prop where
  loc : Located job tab
  prior : ∀ v ∈ job.data.all, TaggedLane.ViewIndex job.ext v (tab v) (TaggedLane.MaskedAt job.x h v)
  refs : ∀ z ∈ c.plan.jobs, z.ends ⊆ job.data.all
  now : ∀ v ∈ job.data.all, a'.run.base.lookup (tab v).addr =
    some (incidentRow (DisjointCoreBack.assigned tab c.plan.jobs a'.ids v))

theorem ledger (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) :
    ∃ tab, a'.Ledger tab := by
  obtain ⟨lo,hi,lane,pair,w,e,wl,er,dis,win,read⟩ := c
  have l : lo = _ := a'.left
  have r : hi = _ := a'.right
  subst lo hi
  obtain ⟨tab,loc,prior,refs,now⟩ := ctx.batch.ledger actual edit wl er
    a'.run.rebuilt a'.run.scrubbed a'.alloc
  exact ⟨tab,loc,prior,refs,now⟩

variable {a'} {t : IncidentTable}

theorem Ledger.carry (post : a'.Ledger t) (actual : Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (fc : Predict q c a'.ids x tags)
    (graph : Graph x c.plan.hull.root base) :
    ∀ v ∈ x.all, ∀ d, Cites a'.run.stage.heap (a'.newTab tags v).addr v d
      (refresh tags (ctx.bg.stock false ++ ctx.bg.stock true)) := by
  intro v mv d n
  have keep {s} (ms : s ∈ ctx.bg.stock false ++ ctx.bg.stock true) : Incident.site tags s ∈ x.both := by
    rw [Data.both,fc.archive,fc.archive]
    rcases List.mem_append.mp ms with m|m
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m))
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem m))
  have pr := fc.projection
  have current := mv
  rw [pr.all] at mv
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mv
  have slot := (ptr_of_located a'.loc mw).eq (ptr_of_located post.loc mw)
  let M := Indexing.layout x (a'.newTab tags)
  have cover : Old.Coverage a'.join.book M x job.data.archive ctx.bg.stock :=
    a'.cover fc.projection fc.body fc.reverse a'.loc
  have idx : M.index (Relabel.loc tags w) = (t w).addr := by
    change (Indexing.mapped job (Relabel.loc tags) a'.tab (Relabel.loc tags w)).addr = _
    rw [pr.mapped_eq a'.tab mw,slot]
  have pin : M.cut (M.index (Relabel.loc tags w)) = false := by
    rw [idx]
    exact decide_eq_false (pr.clear actual edit post.loc mw)
  have alive : M.index (Relabel.loc tags w) ∈ a'.run.base :=
    idx.symm ▸ Finmap.mem_of_lookup_eq_some (post.now _ mw)
  have eq : Origins.get (DisjointCoreBack.assigned t c.plan.jobs a'.ids w) d =
      Origins.get (t w) d := by
    have frame := assigned_frame t c.plan.jobs a'.ids w
    cases d
    · exact frame.2.2.1
    exact frame.2.1
  have before : Read a'.run.base (M.index (Relabel.loc tags w)) (oi d) (.ptr n) ↔
      ∃ e, ∃ s ∈ job.data.archive e, WasAt s d (Relabel.loc tags w) ∧ n = s.addr := by
    rw [idx,cites_iff (post.now _ mw),eq,← cites_iff (post.prior _ mw).record,
      prior_at actual edit post.loc mw]
    constructor
    · rintro ⟨s,ms,h⟩
      rcases List.mem_append.mp ms with m|m
      · exact ⟨false,s,m,h⟩
      exact ⟨true,s,m,h⟩
    rintro ⟨e,s,ms,h⟩
    exact ⟨s,DisjointCoreCreate.Log.both ms,h⟩
  have after := cover.purged pin a'.run.wash.edit current
    (fun e => (ctx.bg.keep e).subset) alive n before
  change Read a'.run.stage.heap (M.index (Relabel.loc tags w)) (oi d) (.ptr n) ↔ _
  rw [after]
  have same (s : SiteData) (ms : s ∈ ctx.bg.stock false ++ ctx.bg.stock true) : WasAt s d w ↔
      OriginAt (Incident.site tags s) d (Relabel.loc tags w) := by
    have e : (Incident.site tags s).endAt d = Incident.bound tags (s.endAt d) := by
      cases d <;> rfl
    rw [OriginAt,e]
    refine and_congr_right fun _ => ⟨?_,fun k => by have eq := congrArg Loc.addr k; exact eq⟩
    intro k
    have old := vertex_in graph (keep ms) d
    rw [e] at old
    exact graph_inj graph old current k
  constructor
  · rintro ⟨i,s,ms,a,e⟩
    have m : s ∈ ctx.bg.stock false ++ ctx.bg.stock true := by
      cases i
      · exact List.mem_append_left _ ms
      exact List.mem_append_right _ ms
    exact ⟨_,List.mem_map_of_mem m,(same s m).mp a,e⟩
  rintro ⟨z,mz,a,e⟩
  obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mz
  have prev := (same s ms).mpr a
  rcases List.mem_append.mp ms with m|m
  · exact ⟨false,s,m,prev,e⟩
  exact ⟨true,s,m,prev,e⟩

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
