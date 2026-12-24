module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSource
import Mathlib.Tactic

/-! Both closed splitters, their endpoints, and their connecting link remain readable in the routed heap. -/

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
set_option maxRecDepth 8192
set_option maxHeartbeats 540000
namespace EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}

open GuardIndex Reestablish
variable {read : GuardAccess}
  {m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read}
  (plan : Plan d us vs m)

open Launch (oldOuter)
local notation "priorCols" => Axis.columns τ (painted τ I K) job.x
local notation "slabLeft" => first.pass.ctx.w.faces.p.point
local notation "slabRight" => first.pass.ctx.w.faces.q.point
local notation "chain" => UpperChain (discretize (oldInner job τ) (job.x.family τ (!b)))
local notation "count" => DCH.Merger.closedColumns
local notation "lowCell" => LowSlot τ (oldInner job τ) (job.x.family τ (!b))
  (storedRows (UpperChain (oldOuter job τ)) rfl) (Reverse.table job τ) slabLeft plan.wing.pre
local notation "highCell" => HighSlot τ (oldInner job τ) (job.x.family τ (!b))
  (storedRows (UpperChain (oldOuter job τ)) rfl) (Reverse.table job τ) slabRight plan.wing.post

variable (model : Cross.Model τ (painted τ I K) I job.x (Axis.columns τ (painted τ I K) job.x))
  (fixed : (painted τ I K).side (!b) = (painted τ J G).side (!b))

local notation "endpoint" => Second.endpoints first.pass.ctx.toSlab (Reverse.bands first)
local notation "bands" => SiteBand.fuse (Reverse.bands first)

open MergerCharges Set
variable {l' r' c' e' : ℝ} {v : Point}

local notation "oldTip" => SiteEnd (oldOuter job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newTip" => SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newEq" => EdgeEquality (edited job τ) (oldInner job τ) (job.x.family τ (!b))
local notation "newTable" => Reverse.table job τ

open Block ArchivePath CutList
variable {r₀ : Block.Frame (3+N)}
  (q : Routed r₀ y events div initial final s a elapsed work)
  {arc guard : SiteData} {east : Bool}

theorem kept_row {z : SiteData} (m : z ∈ job.data.both) (i) (key : i ∈ z.ids)
    {row} (rd : job.ext.lookup i = some row) :
    q.output.heap.lookup i = some row := by
  obtain ⟨d,md⟩ := DisjointCoreCreate.Log.group m
  have old : z ∈ job.x.both := by
    have inside : z ∈ job.x.archive d := by rw [job.post.archive] at md;exact (List.mem_filter.mp md).1
    cases d
    · exact List.mem_append_left _ inside
    exact List.mem_append_right _ inside
  have hit : i ∈ job.x.both.flatMap SiteData.ids := List.mem_flatMap.mpr ⟨_,old,key⟩
  obtain ⟨_,one,two⟩ := q.selected.batch.scrub.batch.changes
  exact q.included _ _ ((two.off _ (Block.archive_off _ hit)).trans
    ((one.off _ (Block.archive_off _ hit)).trans rd))

theorem closed_at {z : SiteData} (m : z ∈ job.data.both) :
    ClosedSite job.x q.output.heap z := by
  obtain ⟨d,md⟩ := DisjointCoreCreate.Log.group m
  obtain ⟨cl,len,tree,stored,lo,hi⟩ := job.post.residents d _ md
  have bd {w : BoundRec} (mw : w ∈ [z.lo,z.hi])
      (a : w.stored job.x job.ext) : w.stored job.x q.output.heap := by
    refine ⟨a.1,kept_row q m _ ?_ a.2.1,?_⟩
    · simp at mw
      rcases mw with rfl | rfl <;> simp [SiteData.ids]
    intro line ml
    obtain ⟨l,r,rd,hs,hp⟩ := a.2.2 _ ml
    refine ⟨l,r,kept_row q m _ ?_ rd,hs,hp⟩
    simp at mw
    change w.line = some line at ml
    rcases mw with rfl | rfl <;> simp [SiteData.ids,ml]
  refine ⟨cl,len,tree,?_,bd (by simp) lo,bd (by simp) hi⟩
  intro i row lookup
  refine kept_row q m i ?_ (stored _ _ lookup)
  have key : i ∈ z.storage.keys := Finmap.mem_of_lookup_eq_some lookup
  simp [SiteData.ids,key]

/-- The arc lies next to the gap. Its outward link locates the neighbor
that shares the selected shield vertex. -/
structure Stock (x : Data) (g : Heap) (east : Bool) (arc guard : SiteData) : Prop where
  edge : ClosedSite x g arc
  wing : ClosedSite x g guard
  header : Indexing.Reads g arc
  neighbor : Indexing.Reads g guard
  step : ∃ r, g.lookup arc.addr = some r ∧ r (if east then 8 else 7) = .ptr guard.addr

theorem stocked (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (ma : arc ∈ job.data.both) (mg : guard ∈ job.data.both)
    (rd : ∃ r, job.ext.lookup arc.addr = some r ∧ r (if east then 8 else 7) = .ptr guard.addr) :
    Stock job.x q.output.heap east arc guard := by
  obtain ⟨r,lk,eq⟩ := rd
  exact ⟨closed_at q ma,closed_at q mg,(q.outer_read actual edit ma east).1,
    (q.outer_read actual edit mg east).1,_,kept_row q ma _ List.mem_cons_self lk,eq⟩


include model fixed
theorem Plan.left_stock (low : lowCell)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) :
    (flagInput q false).reg 0 = .ptr low.data.second.addr ∧
      Stock job.x q.output.heap false low.data.second low.data.first := by
  obtain ⟨⟨pre,eq⟩,one,two⟩ := plan.left_source model fixed low
  refine ⟨by simp [q.flag_site,eq],stocked q actual edit
    (Boundary.on_side job (by simp [eq]) two)
    (Boundary.on_side job (by simp [eq]) one) ?_⟩
  have walk := job.post.spine.2
  rw [eq,List.reverse_append,List.reverse_append] at walk
  exact Walk.head (l:=job.right.reverse) (r:=low.data.first.addr :: pre.reverse) walk

theorem Plan.right_stock (high : highCell)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) :
    (flagInput q true).reg 0 = .ptr high.data.first.addr ∧
      Stock job.x q.output.heap true high.data.first high.data.second := by
  obtain ⟨⟨post,eq⟩,one,two⟩ := plan.right_source model fixed high
  refine ⟨by simp [q.flag_site,eq,front],stocked q actual edit
    (Boundary.on_side job (by simp [eq]) one)
    (Boundary.on_side job (by simp [eq]) two) ?_⟩
  have walk := job.post.spine.1
  rw [eq] at walk
  exact Walk.head walk

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
