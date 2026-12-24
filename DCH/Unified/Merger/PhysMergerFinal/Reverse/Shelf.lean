module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Weave
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Output
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.First
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine ArchiveWindow
open DCH.Unified.JoinDelete Cleanup

open Launch (oldInner edited family)
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h₀ f₀ : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h₀ f₀ src out} {τ : Params}
  {tab : CandidateTable (edited w τ)} {h g f base : Heap} {v m : Word} {es : List Entry}


open Second Refine MergerCharges
open Second.Direction (Keeps bit)

variable {s t : State} {ys zs : List SiteData} {raw : List (BandAt w τ)}
  {k : ℕ} {target : Refinement.RunMem} {elapsed : ℕ} {seed : CursorMem} {a : Enclosed w seed}

open Refinement (First rack arena active)
open GuardWindowBridge Schedule DisjointCoreBack
variable {events : List Event} {div : Heap} {pool : Finset Point}

abbrev bands (first : First a target elapsed τ) : List (BandAt w τ) :=
  Refresh.Parcel.assemble first.pass.plans first.reports

abbrev history (first : First a target elapsed τ) :=
  Refresh.stack first.pass.ctx first.pass.aligned first.ordered.sweep.1

abbrev Shelf (first : First a target elapsed τ) (s : State) (events : List Event) (div : Heap) :=
  Ticket.Output w τ (active (arena target)) s first.entries (bands first) events div

abbrev table (w : Work root I J K G u b flip p xs h₀ f₀ src out) (τ : Params) :=
  storedRows (S:=edited w τ) (UpperChain _) rfl

theorem shelf_runs (ok : Access w τ) (first : First a target elapsed τ)
    (tk : Shelf first s events div) (scratch : Refine.Scratch) :
    ∃ t e k, (program b).Runs (Refine.packed s scratch) (Refine.packed t e) k
      (s.size + slack xs.length (bands first).length) ∧
      Nonempty (Swept w τ (rack w events div) (bands first) (table w τ) s t k) := by
  have inc : Seed.Contains w.ext (rack w events div) :=
    fun _ _ lk => (swapSplit tk.storage).read ((swapSplit tk.split).read (TieBookWrapper.leftRead lk))
  have head : saved s (arg 3) = cur first.entries := by
    rw [tk.bank _ (by decide),first.ordered.saved_eq,Function.update_self]
  have empty : saved s (arg 9) = .nil := by
    rw [tk.bank _ (by decide),first.ordered.saved_eq,Function.update_of_ne (by decide : arg 9 ≠ arg 3)]
    exact first.pass.empty
  exact assemble_runs ok (history first).repaired (history first).packet inc tk.sheet
    first.ordered.fit head empty (table w τ) scratch

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
