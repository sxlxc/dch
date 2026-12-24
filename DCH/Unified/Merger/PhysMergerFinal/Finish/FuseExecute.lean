module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseCoverage
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical

open Historical DisjointCoreWindow
set_option maxHeartbeats 600000
variable {S T : Finset Point} {H R : Finset Shortcut}
  {ss us : List SiteData} {τ : Params} {m : MarkerGap S T H} {z : Point}

open Set Overlay GuardIndex
variable {K N : Finset Shortcut} {E F : Finset Point} {Z : Set ℝ}
  {gs : List (MarkerGap S T H)} {α β : ℝ}


open MarkerGap Exchange
variable {x dst : Data} {d : Bool} {js : List Fuse.Job} {j : Fuse.Job} {M : Finset Shortcut}


variable {y src old : Data} {J : Inputs} {I : Params → Inputs}

open SpineCore SpineCore.Init
variable {ps qs : List SiteData} {g h : Heap} {vs : List Loc} {a : Loc}

variable {b : Bool} {zz : SiteData} {w : ℝ}

open Chord AdjacentRun
variable {root ticks : ℕ} {P : Data → Heap → Prop} {k : Heap}

structure Preserved (I : Params → Inputs) (root : ℕ) (P : Data → Heap → Prop) : Prop where
  facts : ∀ {x h}, P x h → ArchiveNames.Ordinary x ∧ ArchiveNames.Crossings x ∧
    (∃ g localHeap, SpineOverlay x g localHeap) ∧ (∀ᶠ τ in levels, Aligned τ (I τ) x)
  step : ∀ {x h g t gone dst} {j : Job} {pre vs tail}, P x h →
    x.lane j.lane = pre ++ vs ++ tail → StepInput x I j vs → Covered I x j vs →
    Processed x (rinse h vs) root j.lane vs dst g t gone →
    SafeLines x gone →
    (∀ᶠ τ in levels, ∀ d, Tracked dst (I τ) τ d ∧ History.Paired τ (I τ) dst d) →
    P dst (repinned j vs g)

structure Executing (I : Params → Inputs) (P : Data → Heap → Prop)
    (old src x : Data) (h : Heap) (js : List Job) : Prop where
  represented : P x h
  label : Nonempty (Relabeled src x)
  running : InPlay I old src x js
  hosted : ∀ j ∈ js, OnSpine src j

theorem Executing.start (ok : Preserved I root P) (init : P src h)
    (eq : spine src = ps ++ ss ++ qs)
    (geo : ∀ᶠ τ in levels, (I τ).Legal ∧ (∀ d, Tracked src (I τ) τ d) ∧
      Planned τ (I τ) old src (jobs ss)) :
    Executing I P old src src h (jobs ss) := by
  obtain ⟨_,_,⟨g,_,ov⟩,_⟩ := ok.facts init
  exact ⟨init,⟨.refl _⟩,geo.mono fun _ r => ⟨r.1,r.2.1,r.2.2.start r.2.1⟩,
    fun _ m => on_spine ov eq m⟩

theorem Executing.input (p : Executing I P old src x h (j::js)) :
    ∀ᶠ τ in levels, ∃ m : Opening x I j.lane τ, Details τ j m ∧ m.lo.1 ≤ m.hi.1 :=
  p.running.mono fun _ r => r.2.2.details

theorem Executing.paired (p : Executing I P old src x h js) :
    ∀ᶠ τ in levels, ∀ d, Tracked x (I τ) τ d ∧ History.Paired τ (I τ) x d := by
  obtain ⟨lab⟩ := p.label
  exact p.running.mono fun _ r d => ⟨r.2.1 d,r.2.2.paired lab d⟩

theorem Executing.tick (p : Executing I P old src x h (j::js)) (ok : Preserved I root P)
    (one : Action I root j x h dst k ticks) : Executing I P old src dst k js := by
  obtain ⟨pre,vs,tail,g,t,gone,lane,use,act,rfl,_⟩ := one
  obtain ⟨lab⟩ := p.label
  obtain ⟨ord,cross,⟨_,_,ov⟩,aligned⟩ := ok.facts p.represented
  have at_ : StepInput x I j vs := use
  have covered := at_.covered lab ov (p.hosted j List.mem_cons_self)
    (aligned.and (p.paired.mono fun _ r d => (r d).2))
  obtain ⟨next,safe⟩ := p.running.tick lab ord cross lane at_ act
  obtain ⟨changed⟩ := act.relabeled
  have q := lab.trans changed
  have true_ := next.mono fun _ r d => And.intro (r.2.1 d) (r.2.2.paired q d)
  exact ⟨ok.step p.represented lane at_ covered act safe true_,⟨q⟩,next,
    fun j m => p.hosted j (List.mem_cons_of_mem _ m)⟩

theorem Executing.run {rest : List Job} (p : Executing I P old src x h (js ++ rest))
    (ok : Preserved I root P) (run : Actions I root js x h dst k ticks) :
    Executing I P old src dst k rest := by
  induction run with
  | nil => exact p
  | cons one _ ih => exact ih (p.tick ok one)

theorem Executing.done (p : Executing I P old src x h []) :
    ∀ᶠ τ in levels, SpacingAt τ (I τ) x := by
  obtain ⟨lab⟩ := p.label
  exact p.running.mono fun _ r => r.2.2.done lab

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
