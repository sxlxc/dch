module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenScanned
import Mathlib.Tactic

/-! The extreme contacts of the fused slab occur at the extremes of the retained event stream. -/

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


open DCH.Merger.Physical.PaperReplace.EqualityIndex

variable {bs : List (SiteBand S T H)}
local notation "sideEq" => EdgeEquality S T H

theorem put_ends (t : SiteBand S T H) (us : List (SiteBand S T H)) :
    (SiteBand.put t us).reverse.flatMap Ticket.ends =
      us.reverse.flatMap Ticket.ends ++ Ticket.ends t := by
  cases t with
  | ordinary => simp [SiteBand.put]
  | reversed l r =>
    cases r
    · simp [SiteBand.put]
    · cases us with
      | nil => simp [SiteBand.put]
      | cons t ts =>
        cases t with
        | ordinary => simp [SiteBand.put]
        | reversed i j => cases i <;> simp [SiteBand.put,Ticket.ends,Ticket.endAt]

theorem fuse_ends (plain : ∀ t ∈ bs, Ticket.Plain t) :
    (SiteBand.fuse bs).reverse.flatMap Ticket.ends = bs.reverse.flatMap Ticket.ends := by
  induction bs with
  | nil => rfl
  | cons t us ih =>
    have clean := plain t List.mem_cons_self
    have same : SiteBand.normalize t = t := by
      cases t with
      | ordinary t => cases t <;> first | rfl | contradiction
      | reversed => rfl
    change (SiteBand.put t.normalize (SiteBand.fuse us)).reverse.flatMap Ticket.ends = _
    rw [same,put_ends,ih (fun _ m => plain _ (.tail _ m))]
    simp

theorem all_ends (first : First a target elapsed τ) :
    (SiteBand.fuse (Reverse.bands first)).reverse.flatMap Ticket.ends =
      (Reverse.bands first).reverse.flatMap Ticket.ends :=
  fuse_ends fun t m => Ticket.plain first.ordered.fit t (List.mem_reverse.mpr m)

theorem lost (first : First a target elapsed τ)
    (triples : NoThreeCollinear (oldOuter job τ ∪ edited job τ : Finset Point))
    (z : EdgeEquality (oldOuter job τ) (oldInner job τ) (job.x.family τ (!b)))
    (incident : z.l = first.pass.ctx.view.old ∨ z.r = first.pass.ctx.view.old)
    (e : newEq) : z.point ≠ e.point := by
  intro eq
  have ed := first.pass.ctx.fr.edit
  have bad : z.point ∉ oldOuter job τ := by
    intro mem
    exact z.no_vertex ((ed.before.vertices _).mp ((ed.before.inputs _).mpr mem)) rfl
  have stay : z.point ∈ upperClosure (edited job τ) := eq.symm ▸ e.inner
  have keep := Fixed.retain triples first.pass.ctx.fr.shrink z.edge z.along bad stay
  apply CutList.removed_absent ed
  rcases incident with lo|hi
  · rw [← lo];exact upperVertices_subset _ keep.1
  rw [← hi];exact upperVertices_subset _ keep.2.1

theorem left_mark {p u : Point}
    (eq : bandTip false p bs.head? = some u) (ne : p ≠ u) :
    ∃ e : sideEq, e.point = u ∧ (bs.reverse.flatMap Ticket.ends).getLast? = some (false,e) := by
  cases bs with
  | nil => exact (ne (Option.some.inj eq)).elim
  | cons t ts =>
    cases t with
    | ordinary => exact (ne (Option.some.inj eq)).elim
    | reversed a b =>
      cases a <;> cases b <;> try exact (ne (Option.some.inj eq)).elim
      · exact ⟨_,Option.some.inj eq,by simp [Ticket.ends,Ticket.endAt]⟩
      · contradiction

theorem right_mark {p u : Point}
    (eq : bandTip true p bs.getLast? = some u) (ne : p ≠ u) :
    ∃ e : sideEq, e.point = u ∧ (bs.reverse.flatMap Ticket.ends).head? = some (true,e) := by
  rw [← List.head?_reverse] at eq
  cases h : bs.reverse with
  | nil => rw [h] at eq;exact (ne (Option.some.inj eq)).elim
  | cons t ts =>
    rw [h] at eq
    cases t with
    | ordinary => exact (ne (Option.some.inj eq)).elim
    | reversed a b =>
      cases a <;> cases b <;> try exact (ne (Option.some.inj eq)).elim
      · exact ⟨_,Option.some.inj eq,rfl⟩
      · contradiction

theorem no_tips {l r : ℝ} {u : Point}
    (clean : SiteBand.Fused V l r bs)
    (eq : bandTip false u bs.head? = none) :
    bs.reverse.flatMap Ticket.ends = [] := by
  cases h : bs.head? with
  | none => rw [h] at eq;contradiction
  | some t =>
    rw [h] at eq
    have mem : t ∈ bs := List.mem_of_mem_head? (by rw [h];rfl)
    cases t with
    | ordinary => contradiction
    | reversed a b =>
      cases a <;> cases b <;> try contradiction
      rw [(clean.only_join mem).2.2]
      rfl

theorem joined_no_marks (eq : endpoint false = none) :
    (Reverse.bands first).reverse.flatMap Ticket.ends = [] := by
  let rep := (Reverse.history first).repaired
  rw [←all_ends first]
  exact no_tips (u:=slabLeft) (SiteBand.fuse_correct rep.tiling rep.geometry.roofSite) eq

end SweepEdges
end EnclosedSpan
end DCH.Unified.Merger.PhysMergerFinal.Finish
