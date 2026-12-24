module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Balance
public import DCH.Unified.Merger.TwoPhaseEngine.LevelCharges
import Mathlib.Tactic

/-! Read the surviving historical selections from the actual rows written by both sweeps. -/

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
open Start.Bridge (Taken Searches sorting)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}

open Start.Refinement (preparation prepareRate extras)
open Start.Launch (oldInner oldOuter edited)
open ColumnRay Historical MergerCharges
open Mixed.Sweep (Wide)

variable {first : First a target elapsed τ}

open DCH.Merger.Physical BridgeCode
open PhysMergerStep Fusion

def priorOrigins (first : First a target elapsed τ) :=
  siteOrigins first.pass.ctx.w.faces.part.live.bands

def chosen (first : First a target elapsed τ) :=
  PhaseEvent.selections (first.reports.flatMap Prod.snd)

def inputPoints (_ : First a target elapsed τ) :=
  (DisjointCoreFront.packet flip b xs).map (TaggedPoint.eval τ)

abbrev PaintedStep (_ : First a target elapsed τ) : Prop :=
  PosState.TicketStep (painted τ I K) b (TieBookWrapper.winner τ I K p)
    ((DisjointCoreFront.packet flip b xs).map (TaggedPoint.eval τ)) (painted τ J G)

def spent (first : First a target elapsed τ) (old : Finset Point) :=
  (chosen first \ old) \ (inputPoints first).toFinset

theorem prior_small (first : First a target elapsed τ) : (priorOrigins first).card ≤ 48 := by
  have size := first.pass.ctx.aligned.length_eq.trans_le first.pass.ctx.small
  apply (Second.origin_size _).trans
  omega

theorem chosen_bound (first : First a target elapsed τ) {old : Finset Point}
    (overlap : (chosen first ∩ old).card ≤ 48) :
    first.pass.picked ≤ (spent first old).card + 3*xs.length + 102 := by
  have length : (first.reports.flatMap Prod.snd).length = first.pass.picked := by
    rw [first.ordered.sweep.decisions,Refine.decisions,List.length_flatMap]
  have top : first.pass.picked ≤ (chosen first).card + 2*xs.length+54 := by
    rw [←length]
    exact (Refresh.stack_bound first.pass.ctx first.pass.aligned first.ordered.sweep.reports).2.1
  have card (x y : Finset Point) : x.card ≤ (x \ y).card + (x ∩ y).card := by
    apply le_trans _ (Finset.card_union_le _ _)
    exact Finset.card_le_card (by intro z m;by_cases h : z ∈ y <;> simp [m,h])
  have one := card (chosen first) old
  have two := card (chosen first \ old) (inputPoints first).toFinset
  have three := (Finset.card_le_card (Finset.inter_subset_right
    (s₁ := chosen first \ old) (s₂ := (inputPoints first).toFinset))).trans
      (List.toFinset_card_le _)
  have len : (inputPoints first).length = xs.length := by
    simp [inputPoints,DisjointCoreFront.packet]
  unfold spent
  omega

namespace Passage

def newOrigins (d : Passage first s y events div initial final work) :=
  Second.marked τ (d.result.fresh.map Prod.snd)

theorem marked_changed {zs ys : List SiteData}
    (change : List.Forall₂ Normal.Change zs ys) : Second.marked τ ys = Second.marked τ zs := by
  have eq : ys.flatMap (fun z => [z.lo,z.hi]) = zs.flatMap (fun z => [z.lo,z.hi]) := by
    induction change with
    | nil => rfl
    | cons head _ ih =>
      obtain ⟨_,_,_,rfl,_⟩ := head
      rw [List.flatMap_cons,List.flatMap_cons,ih]
      rfl
  simp only [Second.marked,eq]

theorem union (d : Passage first s y events div initial final work) :
    d.newOrigins = Second.marked τ d.result.sw.zs.reverse ∪ Second.marked τ d.result.sw.edit := by
  have eq : d.newOrigins = Second.marked τ (d.result.sta ++ d.result.edit) := by
    unfold newOrigins Second.marked
    ext p
    rw [List.mem_toFinset,List.mem_toFinset]
    exact ((d.result.weave.1.perm.flatMap_right _).filterMap _).mem_iff
  rw [eq,←marked_changed d.result.normal.sta_change,←marked_changed d.result.normal.edit_change]
  simp only [Second.marked,List.flatMap_append,List.filterMap_append,List.toFinset_append]

theorem forward (d : Passage first s y events div initial final work) :
    siteOrigins (Reverse.bands first) ⊆ d.newOrigins := by
  have rows := d.result.sw.stack.models.1
  rw [List.reverse_reverse] at rows
  rw [d.union]
  exact (Second.marked_forward rows).trans Finset.subset_union_left

theorem recorded (d : Passage first s y events div initial final work) :
    chosen first ⊆ d.newOrigins :=
  (Refresh.stack_bound first.pass.ctx first.pass.aligned
    first.ordered.sweep.reports).2.2.trans d.forward

theorem backwards (d : Passage first s y events div initial final work) :
    PhaseEvent.selections d.result.sw.events ⊆ d.newOrigins := by
  rw [d.union]
  exact (Replay.reverse_marked d.result.sw.forest).trans Finset.subset_union_right

theorem preserve (d : Passage first s y events div initial final work) :
    PreservesSelections (painted τ I K) (painted τ J G) (priorOrigins first) d.newOrigins := by
  intro side z _ current sel inside
  have same : side = !b := by
    by_contra h
    have eq : side = b := by cases b <;> cases side <;> simp_all
    subst side
    obtain ⟨_,_,c,_,_,rfl⟩ := mem_siteOrigins.mp sel
    exact Finset.disjoint_left.mp first.pass.ctx.fr.dis (upperVertices_subset _ c.rays.vertex)
      (List.mem_toFinset.mpr current)
  subst side
  rw [Bool.not_not] at inside
  exact d.forward ((Reverse.history first).sites.retain first.pass.ctx.w.faces.part.live.tiling
    (Reverse.history first).repaired.geometry sel inside)

end Passage


end DCH.Unified.Merger.PhysMergerFinal.Finish
