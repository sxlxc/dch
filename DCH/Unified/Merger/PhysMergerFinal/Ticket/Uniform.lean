module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Program
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Identify
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.First
import Mathlib.Tactic

/-! One physical event list works for every valid interpretation of the first pass. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Reverse (Entry Sheet Links Fits EventAt)
open Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g g' : Heap} {east : Bool} {s t v : State}
  {es ys : List Entry} {en : Entry} {events old news : List Event} {item : Event}
  {q : Exact.Query} {j : BandJob} {z : BoundRec}
  {bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {e : EventAt w τ}
variable {marks rest : List (Bool × EventAt w τ)} {change : Bool → Update.Query}
  {r : TieBookWrapper.Row} {i : ℕ}

open Refinement
open Refresh (Parcel)
variable {cursor : CursorMem} {a : Enclosed w cursor} {target : RunMem} {elapsed : ℕ}

theorem uniform (all : ∀ᶠ τ in levels, Nonempty (First a target elapsed τ))
    (search : Bool → Update.Query) :
    ∃ v events div, ∀ τ, ∀ p : First a target elapsed τ,
      program.Runs (active (arena target)) v (20*p.pass.events.length + 350*p.entries.length + 50)
        ((active (arena target)).size + 4*p.entries.length) ∧
      Output w τ (active (arena target)) v p.entries
        (Parcel.assemble p.pass.plans p.reports) events div := by
  obtain ⟨σ,⟨seed⟩⟩ := all.exists
  obtain ⟨v,events,div,first,ok⟩ := program_runs seed.ordered search
  refine ⟨v,events,div,?_⟩
  intro τ p
  obtain ⟨u,raw,box,run,res⟩ := program_runs p.ordered search
  obtain rfl := unique_run first run
  exact ⟨run,res.identify ok⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
