module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Order
public import DCH.Unified.Merger.TwoPhaseEngine.ScanPayload
public import DCH.Unified.Merger.TwoPhaseEngine.GuardedEvents
import Mathlib.Tactic

/-! Interleave the reports produced by refinement with all earlier
reverse fragments, including sites removed from the physical queue. Only
actual refinement probes contribute phase events. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)
open Launch (oldInner oldOuter edited family End Scanned)
open CutList
open CertRefine.Seed (Contains)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z y : SiteData}
  {back : Bool} {s v : State} {τ : Params} {i : Fin 24} {n k : ℕ}
  {pre post : List SiteData}


open Launch (StampedAt Trail)
open ContactBand (Left Right Change)
open Refine (Job Straddles)
open OracleArray Set

variable {a : Enclosed w t} {g g' : Heap} {x : SiteData}
  {l r : End w τ} {c d : Current w τ}
  {e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)}

open Refine (Report Reports PreparedJobs)
open Second (Fragments BySite HistoryStack)
variable {S V T : Finset Point} {H : Finset Shortcut}
  {W : EdgeWindows S (discretize T H)}
  {plans : List (Parcel S T H)} {bands : List (SiteBand S V H)} {reports : List (Report S T H)}

namespace Parcel

def assemble : List (Parcel S T H) → List (Report S T H) → List (SiteBand S T H)
  | [], _ => []
  | .reverse _ lo hi :: ps, rs => .reversed lo hi :: assemble ps rs
  | .probe _ west east :: ps, r :: rs => (west ++ CellTrace.bands r.1 ++ east) ++ assemble ps rs
  | .probe .. :: _, [] => []

def units : Parcel S T H → ℕ
  | .reverse .. => 1
  | .probe _ west east => west.length + 1 + east.length

theorem history
    (fit : bands.Forall₂ (fun band plan => plan.Fits band.lo band.hi) plans)
    (run : Reports W (plans.flatMap Parcel.jobs) reports) :
    BySite W bands (assemble plans reports) (reports.flatMap Prod.snd) (plans.map units).sum := by
  induction fit generalizing reports with
  | nil =>
    cases run
    exact .nil
  | @cons band plan bs ps head tail ih =>
    cases plan with
    | reverse row lo hi => exact .cons (reversed head) (ih run)
    | probe j west east =>
      change List.Forall₂ _ (j::ps.flatMap Parcel.jobs) reports at run
      cases run with
      | cons trace more => exact .cons (after head trace) (ih more)

theorem bound
    (fit : bands.Forall₂ (fun band plan => plan.Fits band.lo band.hi) plans) :
    (plans.map units).sum ≤ 3 * bands.length := by
  induction fit with
  | nil => exact le_rfl
  | @cons band plan bs ps head tail ih =>
    have small : plan.units ≤ 3 := by
      cases plan with
      | reverse => exact (show 1 ≤ 3 by decide)
      | probe j west east =>
        obtain ⟨_,l,r,_⟩ := head
        simp [units]
        omega
    rw [List.length_cons,List.map_cons,List.sum_cons]
    omega

end Parcel

variable {plans₀ : List (Packet w τ)} {prior : List (Former w τ)}
  {results : List (Report (oldInner w τ) (edited w τ) (family w τ))}

def Aligned (a : Enclosed w t) (g : Heap) (τ : Params) (prior : List (Former w τ))
    (plans : List (Packet w τ)) :=
  prior.Forall₂ (fun band plan => plan.Live a g τ ∧ plan.Fits band.lo band.hi) plans

theorem Aligned.ready (al : Aligned a g τ prior plans₀) :
    ∀ j ∈ plans₀.flatMap Parcel.jobs, Ready a g τ j := by
  induction al with
  | nil => simp
  | @cons band plan bs ps head tail ih =>
    intro j hit
    rcases List.mem_append.mp hit with found|next
    · cases plan with
      | reverse => contradiction
      | probe j' left right =>
        obtain rfl := List.mem_singleton.mp found
        exact head.1
    exact ih j next

theorem Aligned.prepared (al : Aligned a g τ prior plans₀) :
    PreparedJobs w.data (!b) τ (plans₀.flatMap Parcel.jobs) := by
  intro j m
  have ready := al.ready _ m
  exact ⟨ready.pending,⟨ready.left,ready.right⟩,ready.model⟩

def stack (ctx : Stage2Input τ (frontSource w.post))
    (al : Aligned a g τ ctx.w.faces.part.live.bands plans₀)
    (run : Reports (sharpWindows (oldInner w τ) (discretize (edited w τ) (family w τ)))
      (plans₀.flatMap Parcel.jobs) results) :
    HistoryStack ctx.toSlab (Parcel.assemble plans₀ results) :=
  ⟨results.flatMap Prod.snd,(plans₀.map Parcel.units).sum,
    Parcel.history (al.imp (fun _ _ h => h.2)) run⟩

theorem stack_bound (ctx : Stage2Input τ (frontSource w.post))
    (al : Aligned a g τ ctx.w.faces.part.live.bands plans₀)
    (run : Reports (sharpWindows (oldInner w τ) (discretize (edited w τ) (family w τ)))
      (plans₀.flatMap Parcel.jobs) results) :
    let raw := Parcel.assemble plans₀ results
    let es := results.flatMap Prod.snd
    raw.length ≤ 72 + 2 * es.length ∧
    es.length ≤ (PhaseEvent.selections es).card + 2*xs.length + 54 ∧
      PhaseEvent.selections es ⊆ siteOrigins raw := by
  have small : ctx.w.faces.part.live.bands.length ≤ 24 := ctx.aligned.length_eq.trans_le ctx.small
  have count := Parcel.bound (al.imp (fun _ _ h => h.2))
  have bound := count.trans (Nat.mul_le_mul_left _ small)
  let stack_ := stack ctx al run
  exact ⟨stack_.fragments.size.trans (Nat.add_le_add_right bound _),
    stack_.turns,stack_.fragments.origins stack_.repaired.geometry.roofSite⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
