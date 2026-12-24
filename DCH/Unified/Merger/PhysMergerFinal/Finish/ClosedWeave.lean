module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ClosedMiddle
import Mathlib.Tactic

/-! The three published lists determine one sequence of side choices at all perturbation levels. -/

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

theorem labelled (d : Passage first s y events div initial final work)
    (edit : PerturbedEdit I K b p xs J G flip) (old : Boundaries job.x) :
    labels b d.result.fresh := by
  intro z m
  have mem : z.2 ∈ PhysMergerStep.stream z.1 d.result.fresh :=
    List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,by simp⟩,rfl⟩
  obtain ⟨l,h⟩ := SweepNames.initial_names d edit old
  cases e : z.1
  · rw [e,d.result.weave.1.2.1] at mem
    exact (l _ mem).polarity
  rw [e,d.result.weave.1.2.2] at mem
  exact (h _ mem).polarity

theorem bits {ys zs : List (Bool × SiteData)}
    (one : labels b ys) (two : labels b zs) (g : Heap)
    (u : ∀ z ∈ ys, LinkedSite g z.2) (v : ∀ z ∈ zs, LinkedSite g z.2)
    (eq : (ys.map Prod.snd).map SiteData.addr = (zs.map Prod.snd).map SiteData.addr) :
    ys.map Prod.fst = zs.map Prod.fst := by
  induction ys generalizing zs with
  | nil =>
    obtain rfl : zs = [] := by simpa using eq.symm
    rfl
  | cons x ys ih =>
    cases zs with
    | nil => contradiction
    | cons y zs =>
      obtain ⟨a,t⟩ := List.cons.inj eq
      obtain ⟨_,_,_,_,lk⟩ := (u _ List.mem_cons_self).header
      obtain ⟨_,_,_,_,rd⟩ := (v _ List.mem_cons_self).header
      rw [a] at lk
      have flags : x.2.flags = y.2.flags := congrFun (Option.some.inj (lk.symm.trans rd)) 6
      have same := congrArg (fun w => Cursor.opposite w Cursor.evens) flags
      simp only [Cursor.opposite_flags,one _ List.mem_cons_self,two _ List.mem_cons_self] at same
      have bit : x.1 = y.1 := by
        cases b <;> cases l : x.1 <;> cases r : y.1 <;> simp [l,r,actual] at same ⊢
      exact congrArg₂ List.cons bit (ih (fun _ m => one _ (.tail _ m)) (fun _ m => two _ (.tail _ m))
        (fun _ m => u _ (.tail _ m)) (fun _ m => v _ (.tail _ m)) t)

theorem transfer {ys zs : List SiteData} {rs : List (Exchange.Record tab T H)}
    (one : List.Forall₂ (History.Corresponds τ) rs ys) (eq : List.Forall₂ GuardLift.Same ys zs) :
    List.Forall₂ (History.Corresponds τ) rs zs := by
  induction one generalizing zs with
  | nil => cases eq;exact .nil
  | cons linked _ ih =>
    cases eq with
    | cons h rest => exact .cons (h.transport linked) (ih rest)

variable {r₀ : Block.Frame (3+N)}
  (q : Block.Routed r₀ y events div initial final s a elapsed work)
  {f₁ : First a (Finish.middle r₀) elapsed τ}

theorem weaves (d : Passage f₁ s y events div initial final work)
    (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div) (old : Boundaries job.x) :
    Weaves d.result.op q.pass.result.sta q.pass.result.edit q.pass.result.fresh := by
  refine ⟨?_,q.pass.result.weave.1.2⟩
  apply Eq.trans _ d.result.weave.1.1
  apply bits (labelled q.pass edit old) (labelled d edit old) y.heap
  · exact fun z m => GuardLift.stored q.pass _ (q.pass.result.weave.1.perm.subset
      (List.mem_map_of_mem m))
  · exact fun z m => GuardLift.stored d _ (d.result.weave.1.perm.subset (List.mem_map_of_mem m))
  exact congrFun (q.same_feeds d edit search) 2

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
