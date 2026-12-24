module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardOld
import Mathlib.Tactic

/-! The two sweeps and subsequent normalization preserve all guards on the emitted sites. -/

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


open DisjointCoreCreate Relabel Refine
namespace GuardLift

variable {z : SiteData} {d : Bool} {e : BoundRec} {x x' : Data} {tags : Links}
  {v : Loc} {vs : List Loc} {w : Option Loc} {rt : Option ℕ} {c : Cut}


open Historical Exchange PhysMergerStep
open Launch (oldInner oldOuter edited family)
variable {S V T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable S}
  {view : SpliceView} {l r : SiteEnd S V H} {high : Bool}

open Stamp
open SplitterFast (fastSplitter)
open CertRefine
variable {a₀ : SiteEnd S V H} {U W : Finset Point} {L : Finset Shortcut} {n : ℕ}
  {old : ProtectedColoring n} {blue red : Option Point} {r₀ : Exchange.Record tab V H}
  {us : List (SiteInput S)} {ws : List (SiteInput U)}

variable {g : Heap} {z' : SiteData} {u' : Loc} {ℓ ℓ' : Line} {e' : BoundRec}
  {w' : Option Loc} {c' : Cut}

open Overlay

def Locked (τ : Params) (S : Finset Point) (z : SiteData) :=
  ∀ V H, Guards τ S V H z

def Kept (τ : Params) (S : Finset Point) (z : SiteData) :=
  Locked τ S z ∧ ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage

theorem of_rows {ys : List SiteData} {bs : List (StoredBand S T H)}
    (ok : List.Forall₂ (Refine.Matches τ) bs ys) : ∀ z ∈ ys, Locked τ S z := by
  induction ok with
  | nil => simp
  | @cons b y _ _ row _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_,ih⟩
    cases b with
    | inverted => contradiction
    | normal => exact row.2.2.2.2

theorem history {W : EdgeWindows S (discretize T H)} {base last : Heap} {prior fresh : List Event}
    {items : List (Mixed.Sweep.Item S T H)} {ys : List SiteData} {a₀ c₀ k₀ : ℕ}
    (hist : Forward.History x d h τ W base s prior items last y ys fresh a₀ c₀ k₀) :
    ∀ z ∈ ys, Kept τ S z := by
  induction hist with
  | stop => simp
  | step one _ _ ih =>
    intro z m
    rcases List.mem_append.mp m with m|m
    · exact ih z m
    cases one with
    | reverse => contradiction
    | scan _ _ _ clean parked =>
      obtain ⟨_,_,rows⟩ := parked
      exact ⟨of_rows rows z m,(clean z m).suspended.2⟩

theorem forest {W : EdgeWindows S T} {V : Finset Point}
    {jobs : List (Refine.Job S V H)} {ys : List SiteData} {ev : List (PhaseEvent S V H)}
    (steps : Refine.Forest W τ jobs ys ev) :
    ∀ z ∈ ys, Locked τ S z := by
  induction steps with
  | nil => simp
  | cons _ _ rows _ ih =>
    intro z m
    exact (List.mem_append.mp m).elim (ih z) (of_rows rows z)

theorem changed {ys zs : List SiteData} (steps : List.Forall₂ Normal.Change ys zs)
    (src : ∀ z ∈ ys, Kept τ S z) : ∀ z ∈ zs, Locked τ S z := by
  induction steps with
  | nil => simp
  | cons a _ ih =>
    obtain ⟨ok,tree⟩ := src _ List.mem_cons_self
    exact List.forall_mem_cons.mpr ⟨fun _ _ => change a (ok _ _) tree,ih fun _ m => src _ (.tail _ m)⟩

theorem sweep (pass : Passage first s y events div initial final work) :
    (∀ z ∈ pass.result.sta, Locked τ (oldInner job τ) z) ∧
    (∀ z ∈ pass.result.edit, Locked τ (edited job τ) z) := by
  refine ⟨changed pass.result.normal.sta_change ?_,changed pass.result.normal.edit_change ?_⟩
  · intro z m
    rw [pass.result.stationary] at m
    exact history first.pass.history z (first.ordered.parked.subset (List.mem_reverse.mp m))
  intro z m
  obtain ⟨_,_,_,clean⟩ := pass.result.sw.closed.rows
  exact ⟨forest pass.result.sw.forest z m,(clean z m).suspended.2⟩

end GuardLift
end DCH.Unified.Merger.PhysMergerFinal.Finish
