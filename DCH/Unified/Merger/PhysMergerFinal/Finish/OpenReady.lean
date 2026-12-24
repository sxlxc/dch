module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPortion
public import DCH.Unified.Merger.PhysMergerFinal.Border.Edges
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeMode
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Keys
import Mathlib.Tactic

/-! Show that the physical arc exposes a boundary finger and has real keys throughout the candidate interval. -/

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

local notation "loX" => Prod.fst (job.lo.eval τ)
local notation "hiX" => Prod.fst (job.hi.eval τ)
local notation "newVertex" => PointCertificate (edited job τ) (oldInner job τ) (job.x.family τ (!b))


variable {x w z : SiteData} {rows : List Loc} {l₁ l₂ : newTip}

open CertRefine

theorem inner_points {l r : SiteEnd S T H} {u : Data} {d : Bool}
    (seg : Border.Interval u d τ rows l r) {v : Point} (m : v ∈ rows.map (Loc.eval τ)) :
    v ∈ interior (clippedRegion (upperClosure T) H) := by
  rw [seg.items,closedPart,List.mem_filter,decide_eq_true_eq] at m
  have vertex := mem_upperChain.mp m.1
  have edge (e : SiteEnd S T H) (same : v.1 = e.point.1) :
      v ∈ interior (clippedRegion (upperClosure T) H) := by
    cases e with
    | equality a => exact (a.no_vertex vertex same).elim
    | selected a => exact (upperVertex_x_injective vertex a.rays.vertex same) ▸ a.inside
  rcases m.2.1.eq_or_lt with eq|lt
  · exact edge l eq.symm
  rcases m.2.2.eq_or_lt with eq|gt
  · exact edge r eq
  rw [←seg.model.clipped]
  exact interior_iff_roof.mpr ⟨seg.model.outerSpan _ m.2,
    (RoofSite.vertex_height vertex).trans_lt (seg.above _ ⟨lt,gt⟩)⟩

def Real (job : Start.Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  ∀ {l r : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b))} {rows : List Loc},
    Border.Interval job.data b τ rows l r →
      (∀ v ∈ rows, v.virtual = false) ∧ (Candidate.keys rows).Pairwise (· < ·)

theorem real (job : Start.Work root I J K G u b flip p xs h f src out) (legal : J.Legal) :
    ∀ᶠ τ in levels, Real job τ := by
  filter_upwards [job.ordered,visible_padding J G b] with τ ctx padding
  obtain ⟨ctx,_⟩ := ctx
  have src : (job.data.lane b).map Loc.point = source J G b := (ctx.lanes b).1
  have lane : (source J G b).map (TaggedPoint.eval τ) = UpperChain (edited job τ) := by
    rw [←src,List.map_map]
    exact (ctx.chains b).order
  intro l r rows seg
  suffices ok : ∀ v ∈ rows, v.virtual = false from
    ⟨ok,Reverse.real_order legal src seg.sub ok⟩
  intro v mv
  by_contra virtual
  have entry := List.mem_map_of_mem (f:=Loc.eval τ) mv
  have inside := inner_points seg entry
  rw [seg.items,closedPart,List.mem_filter,decide_eq_true_eq] at entry
  have vertex : v.eval τ ∈ upperVertices (edited job τ) := mem_upperChain.mp entry.1
  have visible := padding v (by rw [←src];exact List.mem_map_of_mem (seg.sub.subset mv))
    virtual (by rw [lane];exact upperChain_increasing _)
    (by rw [lane];exact seg.span _ entry.2)
  have incl : upperClosure (oldInner job τ) ⊆ upperClosure (painted τ J G).points := by
    apply upperClosure_mono
    intro q mq
    exact Tie.side_in (List.mem_toFinset.mp mq)
  have exposed : v.eval τ ∈ upperVertices (painted τ J G).points := mem_upperChain.mp visible
  have other : v.eval τ ∈ upperVertices (oldInner job τ) :=
    ⟨(mem_clippedRegion.mp (interior_subset inside)).1,
      fun a ha b hb e => exposed.2 (incl ha) (incl hb) e⟩
  exact Finset.disjoint_left.mp ctx.fr.dis (upperVertices_subset _ other) (upperVertices_subset _ vertex)

def Available (job : Start.Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  ∀ z ∈ History.plain job.x b, Border.Regular z ∧
    Stamp.Guards τ (oldOuter job τ) (oldInner job τ) (job.x.family τ (!b)) z

theorem available (firm : ∀ z ∈ History.plain job.x b, Normal.Firm z.handle z.storage)
    (colors : Stamp.GuardedArchive job.x I K) : ∀ᶠ τ in levels, Available job τ := by
  filter_upwards [colors] with τ c z mz
  obtain ⟨inc,owner⟩ := List.mem_filter.mp mz
  exact ⟨fun _ tree => ((firm z mz).result tree).2,c b z (Data.mem_serial.mp inc)
    (Option.isNone_iff_eq_none.mp owner) _ _⟩

theorem available_west {g : Heap} (low : lowCell) (live : Available job τ)
    (closed : CutList.ClosedSite job.x g low.data.second) :
    Border.Exposed low.data.second := by
  have mem : low.data.second ∈ History.plain job.x b :=
    plan.inside.1 (by simp only [low.data.source];simp)
  obtain ⟨_,graph⟩ := (frontSource job.post).graph
  have len := ((graph.resident b).keyOrder _ (Data.mem_serial.mp (List.mem_filter.mp mem).1)).length_eq
  obtain ⟨reg,guards⟩ := live _ mem
  refine Border.exposed low.data.arc reg guards len low.data.two.low low.data.two.high
    (low.data.arc.valid.1.points.trans low.data.two.points.symm) closed ?_ (.inr rfl)
  intro nil
  have hit : low.shield.origin ∈ low.data.second.inner.map (Loc.eval τ) := by
    rw [low.data.two.points]
    exact List.mem_filter.mpr ⟨mem_upperChain.mpr low.shield.rays.vertex,
      decide_eq_true ⟨le_rfl,low.data.arc.valid.2.1.1.le⟩⟩
  simp [nil] at hit

theorem available_east {g : Heap} (high : highCell) (live : Available job τ)
    (closed : CutList.ClosedSite job.x g high.data.first) :
    Border.Exposed high.data.first := by
  have mem : high.data.first ∈ History.plain job.x b :=
    plan.inside.2 (by simp only [high.data.source];simp)
  obtain ⟨_,graph⟩ := (frontSource job.post).graph
  have len := ((graph.resident b).keyOrder _ (Data.mem_serial.mp (List.mem_filter.mp mem).1)).length_eq
  obtain ⟨reg,guards⟩ := live _ mem
  refine Border.exposed high.data.arc reg guards len high.data.one.low high.data.one.high
    (high.data.arc.valid.1.points.trans high.data.one.points.symm) closed ?_ (.inl rfl)
  intro nil
  have hit : high.shield.origin ∈ high.data.first.inner.map (Loc.eval τ) := by
    rw [high.data.one.points]
    exact List.mem_filter.mpr ⟨mem_upperChain.mpr high.shield.rays.vertex,
      decide_eq_true ⟨high.data.arc.valid.2.1.1.le,le_rfl⟩⟩
  simp [nil] at hit

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
