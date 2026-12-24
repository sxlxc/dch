module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LedgerExterior
import Mathlib.Tactic

/-! Pay on all ordinary rows of the physical archive. Crossing rows have no splitter credit. -/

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
open PhysMergerStep Fusion Overlay
open DisjointCoreWindow.History

namespace Selection

variable {x : Data} {g : Heap} {r : ℕ} {z : SiteData}

theorem crossing (graph : Graph x r g) (cert : BareCertificate τ I x)
    (mem : z ∈ x.both) (hit : z.owner ≠ none) : siteReserve z = 0 := by
  obtain ⟨d,m⟩ : ∃ d, z ∈ x.archive d :=
    (List.mem_append.mp mem).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨o,ho⟩ := Option.ne_none_iff_exists'.mp hit
  have nil := ((cert.directions d).crossings z m o ho).1
  obtain ⟨c,tree⟩ := ((graph.resident d).trees z m).2.2.1
  have empty : z.entries = [] := by simp [SiteData.entries,nil]
  have zero := (show SplitterFast.closed _ _ _ _ _ from tree).resolve_right
    (fun h => h.1 empty)
  simp [siteReserve,nil,zero.2.2.1]

theorem plain_reserve (graph : Graph x r g) (cert : BareCertificate τ I x) :
    archiveReserve (x.both.filter fun z => z.owner.isNone) = x.reserve := by
  suffices ∀ ys : List SiteData, ys ⊆ x.both →
      archiveReserve (ys.filter fun z => z.owner.isNone) = archiveReserve ys by
    rw [this x.both (by exact fun _ h => h),Data.both,Data.reserve]
    simp [archiveReserve]
  intro ys sub
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    have tail := ih (fun _ m => sub (.tail _ m))
    have add (x : SiteData) (xs) : archiveReserve (x::xs) = siteReserve x + archiveReserve xs := rfl
    by_cases h : a.owner = none
    · simp only [List.filter_cons,h,Option.isNone_none,↓reduceIte,add,tail]
    have fee := crossing graph cert (sub List.mem_cons_self) h
    simp [h,add,tail,fee]

def costView (τ : Params) (z : SiteData) := (siteReserve z,Second.marked τ [z])

theorem observations {ys zs : List SiteData}
    (pack : (ys.map (costView τ)).Perm (zs.map (costView τ))) :
    archiveReserve ys = archiveReserve zs ∧ Second.marked τ ys = Second.marked τ zs := by
  constructor
  · have h := (pack.map Prod.fst).sum_eq
    rw [List.map_map,List.map_map] at h
    exact h
  have atRow (xs : List SiteData) (v : Point) :
      v ∈ Second.marked τ xs ↔ ∃ pair ∈ xs.map (costView τ), v ∈ pair.2 := by
    simp [marked_iff,costView]
  ext v
  rw [atRow,atRow]
  exact exists_congr fun p => and_congr pack.mem_iff Iff.rfl

end Selection

namespace Passage

def fresh (d : Passage first s y events div initial final work) :=
  d.result.fresh.map Prod.snd ++ job.data.both.filter fun z => z.owner.isNone

theorem keep (d : Passage first s y events div initial final work) :
    PreservesSelections (painted τ I K) (painted τ J G)
      (marks τ job.x) (Second.marked τ d.fresh) := by
  intro d' q orig live m inside
  rw [fresh,Selection.appended]
  exact (Finset.mem_union.mp (Selection.prior first m)).elim
    (fun h => Finset.mem_union_left _ (d.preserve d' q orig live h inside))
    (fun h => Finset.mem_union_right _ h)

theorem selected (d : Passage first s y events div initial final work) :
    chosen first ⊆ Second.marked τ d.fresh := by
  rw [fresh,Selection.appended]
  exact d.recorded.trans Finset.subset_union_left

def capital (I : Inputs) (K : Finset Point) (x : Data) (τ : Params) :=
  account (painted τ I K) (marks τ x) x.reserve

theorem full (d : Passage first s y events div initial final work)
    (now : Current job τ) (step : PaintedStep first) {c : SpineCore.Columns}
    (geo : SpineCore.Geometry τ (painted τ I K) job.x h c) :
    frontTime xs + (elapsed + 1 + work) +
      account (painted τ J G) (Second.marked τ d.fresh) (archiveReserve d.fresh) ≤
      capital I K job.x τ + costRate * (1 + xs.length) +
        linearRate*job.m + C_slice*first.pass.tested := by
  have bound := (Finset.card_le_card (Selection.overlap first step geo)).trans (prior_small first)
  have total := d.account_bound now step d.keep d.selected bound
  have eq : archiveReserve d.fresh = archiveReserve (d.result.fresh.map Prod.snd) + untouched job := by
    simp [archiveReserve,fresh,untouched]
  rw [eq]
  exact total

theorem posted (d : Passage first s y events div initial final work)
    (now : Current job τ) (step : PaintedStep first) {c : SpineCore.Columns}
    (geo : SpineCore.Geometry τ (painted τ I K) job.x h c)
    {x : Data} {g : Heap} (graph : Graph x root g) (cert : Certificate τ (painted τ J G) x)
    (paid : (d.fresh.map (Selection.costView τ)).Perm
      ((x.both.filter fun z => z.owner.isNone).map (Selection.costView τ))) :
    frontTime xs + (elapsed + 1 + work) + capital J G x τ ≤
      capital I K job.x τ + costRate * (1 + xs.length) +
        linearRate*job.m + C_slice*first.pass.tested := by
  obtain ⟨reserve,old⟩ := Selection.observations paid
  have total := d.full now step geo
  rw [reserve,Selection.plain_reserve graph cert.bare,old] at total
  exact total

end Passage


end DCH.Unified.Merger.PhysMergerFinal.Finish
