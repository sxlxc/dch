module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenNamedBase
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RoutedBill
import Mathlib.Tactic

/-! The emitted and exterior sites retain valid guard tests at all sufficiently small perturbations. -/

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

theorem pairing {ys zs : List SiteData} (one : References job.data d ys)
    (two : References job.data d zs)
    (u : ∀ z ∈ ys, LinkedSite g z) (v : ∀ z ∈ zs, LinkedSite g z)
    (eq : ys.map SiteData.addr = zs.map SiteData.addr) :
    List.Forall₂ Same ys zs := by
  induction ys generalizing zs with
  | nil =>
    obtain rfl : zs = [] := by simpa using eq.symm
    exact .nil
  | cons z ys ih =>
    cases zs with
    | nil => contradiction
    | cons y zs =>
      obtain ⟨a,t⟩ := List.cons.inj eq
      exact .cons (consistent (one _ List.mem_cons_self) (two _ List.mem_cons_self)
        (u _ List.mem_cons_self) (v _ List.mem_cons_self) a)
        (ih (fun _ m => one _ (.tail _ m)) (fun _ m => two _ (.tail _ m))
          (fun _ m => u _ (.tail _ m)) (fun _ m => v _ (.tail _ m)) t)

theorem stored (d : Passage first s y events div initial final work) :
    ∀ z ∈ d.result.sta ++ d.result.edit, LinkedSite y.heap z :=
  fun z m => (d.result.published.sites z m).mono (fun _ _ rd => d.result.published.split.read rd)

theorem paired {ys zs : List SiteData} (eq : List.Forall₂ Same ys zs)
    (src : ∀ z ∈ ys, Locked τ S z) : ∀ z ∈ zs, Locked τ S z := by
  induction eq with
  | nil => simp
  | cons ok _ ih =>
    exact List.forall_mem_cons.mpr ⟨fun _ _ => ok.guard (src _ List.mem_cons_self _ _),ih fun _ m => src _ (.tail _ m)⟩

end GuardLift

namespace Block
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)

theorem Routed.same_sites {f₁ : First a (middle r) elapsed τ}
    (d : Passage f₁ s y events div initial final work) (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div) (old : Boundaries job.x) :
    List.Forall₂ GuardLift.Same d.result.sta q.pass.result.sta ∧
    List.Forall₂ GuardLift.Same d.result.edit q.pass.result.edit := by
  obtain ⟨one,two⟩ := SweepNames.initial_names d edit old
  obtain ⟨three,four⟩ := SweepNames.initial_names q.pass edit old
  have eq := q.same_feeds d edit search
  exact ⟨GuardLift.pairing one three
    (fun _ m => GuardLift.stored d _ (List.mem_append_left _ m))
    (fun _ m => GuardLift.stored q.pass _ (List.mem_append_left _ m)) (congrFun eq.symm 0),
    GuardLift.pairing two four
    (fun _ m => GuardLift.stored d _ (List.mem_append_right _ m))
    (fun _ m => GuardLift.stored q.pass _ (List.mem_append_right _ m)) (congrFun eq.symm 1)⟩

structure Context.Valid (ctx : Context q) : Prop where
  image : Indexing.PlainImage ctx.archive (sta q) ctx.rows
  extra : ExtendedRows job (sta q) ctx.rows

theorem Context.valid_original (old : Boundaries job.x)
    (edit : PerturbedEdit I K b p xs J G flip) (search : Bridge.Searches job events div) :
    Context.Valid q (.original q) := by
  obtain ⟨one,two⟩ := SweepNames.initial_names q.pass edit old
  refine ⟨Indexing.plain_image edit search q.geo q.pass q.parts,one,two,Indexing.sound_pass q.pass,?_⟩
  filter_upwards [q.selected.passages] with τ selected
  obtain ⟨f₁,pass,_⟩ := selected
  obtain ⟨left,right⟩ := q.same_sites pass edit search old
  obtain ⟨first,second⟩ := GuardLift.sweep pass
  exact ⟨GuardLift.paired left first,GuardLift.paired right second⟩

namespace Assemble
variable {ctx : Context q} (c : Records q ctx) (ids : List ℕ) (g : Heap)
  (pre post : Bool → List SiteData) (rim : List Loc) {k : Heap}

theorem guardAt (alloc : Alloc q c k ids)
    (extra : ExtendedRows job (sta q) ctx.rows)
    (guards : Stamp.GuardedArchive job.x I K) :
    Stamp.GuardedArchive (result q c ids g pre post rim) J G := by
  filter_upwards [GuardLift.exterior guards,extra.safe] with τ exterior locks
  intro d z m own V H
  obtain ⟨v,plain,rfl,hit⟩ := no_owner q c ids g pre post rim alloc m own
  apply GuardLift.relabel
  rcases hit with mem | mem
  · by_cases db : d = b
    · subst d
      exact locks.2 _ (by simpa [freshAt,plainSide] using mem) _ _
    have other : d = !b := by cases d <;> cases b <;> first | contradiction | rfl
    have recorded : v ∈ sta q := by simpa [freshAt,plainSide,db] using mem
    subst d
    exact locks.1 _ recorded _ _
  exact exterior _ _ mem plain _ _

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
