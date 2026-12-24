module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenContacts
import Mathlib.Tactic

/-! An exposed side reads the new separator and both adjacent lane edges from the closest retained divider. -/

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


structure Rim (job : Start.Work root I J K G u b flip p xs h f src out) (τ : Params)
    (g : Heap) (tag : Word)
    (e : EdgeEquality (edited job τ) (oldInner job τ) (job.x.family τ (!b)))
    (x : Exact.Query) : Prop where
  current : e.point.1 ∈ Ioo (job.lo.eval τ).1 (job.hi.eval τ).1
  read : ∃ i, tag = .ptr i ∧ g.lookup i = some (Contact.divider x)
  first : x.a ∈ job.data.lane (!b) ∧ x.b ∈ job.data.lane (!b)
  second : x.c ∈ job.data.lane b ∧ x.d ∈ job.data.lane b
  west : x.c.eval τ = e.l
  east : x.d.eval τ = e.r
  bracket : Bracket τ (oldInner job τ) x.a x.b e.point.1
  along : e.point ∈ _root_.segment ℝ (x.a.eval τ) (x.b.eval τ)
  exact : Exact.Intersection x τ e.point

theorem rim (first : First a target elapsed τ)
    (triples : NoThreeCollinear (oldOuter job τ ∪ edited job τ : Finset Point))
    {e : newEq} {i : ℕ} {z : Ticket.Mark job τ}
    (ok : Fits job τ div i z)
    (mem : z ∈ (Reverse.bands first).reverse.flatMap Ticket.ends)
    (pt : z.2.point = e.point) :
    ∃ x, Rim job τ div (.ptr i) e x := by
  have strict := internal first triples mem
  rw [pt] at strict
  obtain ⟨x,found,look⟩ := ok
  have seg := Exterior.segment_column found.facing.2.2.1.le found.along
  rw [pt] at seg
  have same := event_edge_unique upperVertex_x_injective found.facing e.edge .finite
    ⟨lt_of_le_of_ne seg.1 (e.no_vertex found.facing.1),
      lt_of_le_of_ne seg.2 (e.no_vertex found.facing.2.1).symm⟩ e.column
  obtain ⟨l,r⟩ := Prod.mk.inj same
  refine ⟨x,⟨lt_of_not_ge fun h => strict (.inl h),lt_of_not_ge fun h => strict (.inr h)⟩,
    ⟨i,rfl,look⟩,found.first,found.second,l,r,?_,?_,pt ▸ found.exact⟩
  · rw [←pt];exact ⟨by rw [found.left,found.right];exact z.2.edge,
      by rw [found.left,found.right];exact Ioo_subset_Icc_self z.2.column⟩
  rw [←pt,found.left,found.right];exact z.2.along

theorem first_fit {z : Ticket.Mark job τ} (seq : List.Forall₂ (Fits job τ div) is ms)
    (eq : ms.head? = some z) :
    ∃ i, front is = .ptr i ∧ Fits job τ div i z := by
  cases seq with
  | nil => contradiction
  | cons ok _ => cases Option.some.inj eq;exact ⟨_,rfl,ok⟩

theorem west_rim (low : lowCell)
    (triples : NoThreeCollinear (oldOuter job τ ∪ edited job τ : Finset Point))
    (active : Boundary.west first.pass.ctx.w = true)
    {e : newEq} (tip : endpoint false = some e.point)
    (seq : List.Forall₂ (Fits job τ div) is
      ((Reverse.bands first).reverse.flatMap Ticket.ends).reverse) :
    ∃ x, Rim job τ div (front is) e x := by
  have ne : slabLeft ≠ e.point := by
    have inc := Boundary.on_left low.guard_ low.key active
    exact fun eq => lost first triples low.guard_ (.inr inc.2) e (low.key.trans eq)
  obtain ⟨z,eq,last⟩ := left_mark (bs:=SiteBand.fuse (Reverse.bands first)) tip ne
  rw [all_ends first] at last
  obtain ⟨i,link,ok⟩ := first_fit seq (by rw [List.head?_reverse,last])
  rw [link]
  exact rim first triples ok (List.mem_of_getLast? last) eq

theorem east_rim (east : highCell)
    (triples : NoThreeCollinear (oldOuter job τ ∪ edited job τ : Finset Point))
    (active : Boundary.east first.pass.ctx.w = true)
    {e : newEq} (tip : endpoint true = some e.point)
    (seq : List.Forall₂ (Fits job τ div) is
      ((Reverse.bands first).reverse.flatMap Ticket.ends).reverse) :
    ∃ x, Rim job τ div (optPtr is.getLast?) e x := by
  have ne : slabRight ≠ e.point := by
    have inc := Boundary.on_right east.guard_ east.key active
    exact fun eq => lost first triples east.guard_ (.inl inc.1) e (east.key.trans eq)
  obtain ⟨z,eq,head⟩ := right_mark (bs:=SiteBand.fuse (Reverse.bands first)) tip ne
  rw [all_ends first] at head
  have back := List.forall₂_reverse_iff.mpr seq
  rw [List.reverse_reverse] at back
  obtain ⟨i,link,ok⟩ := first_fit back head
  have h : optPtr is.getLast? = front is.reverse := by
    rw [←List.head?_reverse]
    cases is.reverse <;> rfl
  rw [h,link]
  exact rim first triples ok (List.mem_of_mem_head? (by rw [head];rfl)) eq

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
