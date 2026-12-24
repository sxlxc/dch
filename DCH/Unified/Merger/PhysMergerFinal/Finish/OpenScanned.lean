module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenReadings
import Mathlib.Tactic

/-! The divider pass skips both exterior tickets and selects precisely the repaired equalities. -/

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


namespace SweepEdges
open ColumnRay Fusion SymbolicApply
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false repeatWhileNeq whileNeq_done whileNeq_step)
variable {st : Tape} {g : Heap} {lo hi : Loc} {slotId : ℕ} {ev : Event}
  {pt : Point} {l₀ r₀ : Word} {query : Exact.Query}

open Block
variable {r₀ : Block.Frame (3+N)}
  (q : Routed r₀ y events div initial final s a elapsed work)
  {es : List Event} {ms : List (Ticket.Mark job τ)} {is : List ℕ}
local notation "emarks" => Ticket.Mark job τ




theorem endpoints (job : Start.Work root I J K G u b flip p xs h f src out) :
    job.lo ∈ job.data.lane b ∧ job.hi ∈ job.data.lane b := by
  obtain ⟨_,_,_,now⟩ := job.post.model.span
  simp [now]

theorem internal (first : First a target elapsed τ)
    (triples : NoThreeCollinear (oldOuter job τ ∪ edited job τ : Finset Point))
    {z : Ticket.Mark job τ} (mem : z ∈ ((Reverse.bands first).reverse.flatMap Ticket.ends)) : ¬Zone.Outside job.lo job.hi τ z.2.point := by
  have rep := (Reverse.history first).repaired
  have bound := Ticket.regenerated first.pass.ctx (Reverse.history first).repaired rfl rfl triples mem
  obtain ⟨c,same⟩ := Ticket.swap rep (Ticket.column_range rep.tiling mem)
  have here : ChainAt (job.data.lane b) τ (edited job τ) := first.pass.ctx.chains b
  have edge (v) (h : v ∈ job.data.lane b) : (Loc.eval τ v).1 ≠ z.2.point.1 := by
    rw [← same]
    exact c.no_vertex (by rw [←mem_upperChain,←here.order];exact List.mem_map_of_mem h)
  exact fun h => h.elim (fun m => edge _ (endpoints job).1 (le_antisymm bound.1 m))
    (fun m => edge _ (endpoints job).2 (le_antisymm m bound.2))

theorem skipped {east : Bool} (side : Ticket.Fringe job τ east ms) :
    ms.filter (fun m => decide (¬Zone.Outside job.lo job.hi τ m.2.point)) = [] := by
  refine List.filter_eq_nil_iff.mpr ?_
  intro z hz
  have off := (side.2 z hz).2.1
  have skip : Zone.Outside job.lo job.hi τ z.2.point := by
    cases east
    · exact Or.inl (le_of_lt off)
    exact Or.inr (le_of_lt off)
  simp [skip]

theorem records (d : Passage first s y events div initial final work)
    (triples : NoThreeCollinear (oldOuter job τ ∪ edited job τ : Finset Point)) :
    ∃ ms : List (Ticket.Mark job τ),
      List.Forall₂ (Fits job τ div) (dividers (emitted events)) ms ∧
      ms.filter (fun m => decide (¬Zone.Outside job.lo job.hi τ m.2.point)) = ((Reverse.bands first).reverse.flatMap Ticket.ends).reverse := by
  have tk := d.taken.shelf
  have sep (i) (m : i ∈ events) : i.row 2 = .ptr i.query.sep := by
    obtain ⟨_,_,_,_,row,_⟩ := Ticket.Output.stamp tk m
    rw [row];rfl
  have keys := (Ticket.collected_queue tk.log.unique tk.separate sep).1
  obtain ⟨r,l,e,w,_,_,onRows⟩ := d.taken.origins
  rw [emitted,keys]
  refine ⟨_,List.forall₂_reverse_iff.mpr (stamps onRows),?_⟩
  rw [List.filter_reverse,List.filter_append,List.filter_append,skipped e,skipped w,
    List.nil_append,List.append_nil]
  congr 1
  exact List.filter_eq_self.mpr (fun _ m => decide_eq_true (internal first triples m))

theorem scan (d : Passage first s y events div initial final work)
    (triples : NoThreeCollinear (oldOuter job τ ∪ edited job τ : Finset Point))
    (signs : Signs job τ) (hp : st.heap = q.output.heap)
    (initial_ : Cursor st job.lo job.hi (headE (emitted events)) .nil .nil) :
    ∃ t ids, drive.Runs st t ((fee+2)*(emitted events).length+1) st.size ∧
      t.heap = st.heap ∧ Cursor t job.lo job.hi .nil (front ids) (optPtr ids.getLast?) ∧
      List.Forall₂ (Fits job τ div) ids ((Reverse.bands first).reverse.flatMap Ticket.ends).reverse := by
  obtain ⟨ms,seq,inside⟩ := records d triples
  obtain ⟨t,run,g,c⟩ := drive_runs (past:=[]) (τ:=τ)
    (ps:=ms.map fun m => m.2.point) initial_ (hp.symm ▸ (ledger q).2)
    (hp.symm ▸ read_marks q signs seq)
    (hp.symm ▸ cache q (endpoints job).1) (hp.symm ▸ cache q (endpoints job).2)
  have ok := retained (lo:=job.lo) (hi:=job.hi) seq
  rw [inside] at ok
  exact ⟨t,_,run,g,c,ok⟩

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
