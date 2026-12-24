module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Extended
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Uniform
import Mathlib.Tactic

/-! The extended physical run has one event stream and heap at every sufficiently small perturbation. -/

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

open Set
open PhysMergerFinal.Finish
open DisjointCoreCreate.Bridge (Consecutive)
variable {o t₀ : OwnerRec} {l r : Loc} {A B : Inputs}

open Refine (main packed Code Scratch)
open Cost (Recorded Words Encodes)
variable {j : Fin 6} {words : Words} {init : Scratch} {marks : List (Mark w τ)}
open Refinement
open Refresh (Parcel)
variable {cursor : CursorMem} {a : Enclosed w cursor} {target : RunMem} {elapsed : ℕ}


theorem uniform_outer (all : ∀ᶠ τ in levels, Nonempty (First a target elapsed τ))
    (search : Bool → Update.Query)
    (rc : Recorded (journal init) w.x w.lo w.a.pivot w.hi) :
    ∃ v events div, Serves w events ∧ ∀ᶠ τ in levels, ∀ p : First a target elapsed τ,
      extended.Runs (packed (active (arena target)) init) (packed v init)
        (20*p.pass.events.length + 350*p.entries.length + 320)
        ((active (arena target)).size + 4*p.entries.length + 4) ∧
      Output w τ (active (arena target)) v p.entries
        (Parcel.assemble p.pass.plans p.reports) events div ∧
      Trace w τ (Parcel.assemble p.pass.plans p.reports) events div := by
  obtain ⟨σ,⟨seed⟩,ok⟩ := (all.and (adequate w)).exists
  obtain ⟨v,events,div,first,res,served,_⟩ := extended_runs seed.ordered search rc ok
  refine ⟨v,events,div,served,?_⟩
  filter_upwards [adequate w] with τ good
  intro p
  obtain ⟨u,raw,box,run,result,_,orig⟩ := extended_runs p.ordered search rc good
  have eq := congrArg (Store.base (R:=R_tp) (K:=R_win+R_tp)) (unique_run first run)
  change (v.extend init).base = (u.extend init).base at eq
  rw [Store.base_extend,Store.base_extend] at eq
  subst u
  obtain ⟨_,keys,rows⟩ := agreement result.readable res.readable (result.head.symm.trans res.head)
  have boxes := same_subheap result.boxes res.boxes (by rw [result.keys,res.keys,keys])
  subst box
  obtain ⟨r,l,e,u,hr,hl,ok⟩ := orig
  obtain ⟨_,_,_,_,order⟩ := res.ordered
  exact ⟨run,result.identify res,r,l,e,u,hr,hl,same_stamps ok order rows⟩
end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
