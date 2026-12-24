module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.SelectOuter
import Mathlib.Tactic

/-! Use six comparisons per journal entry to suppress removed dividers and to prevent duplicate emission. -/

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

def position (i : Fin 32) := Fin.castLE (show 32 ≤ R_win+R_tp by unfold R_tp R_core;omega) i
def address (i : Fin 32) := Fin.natAdd R_tp (position i)
def journal (x : Scratch) : Words := x ∘ position

theorem address_eq (s) (init : Scratch) (i) :
    (packed s init).reg (address i) = journal init i :=
  Banks.right_reg _ _ _ _

def decideEntry (east : Bool) (j : Fin 6) (yes no : Code) : Code :=
  let a := address (Cost.slot j 2)
  let b := address (Cost.slot j 3)
  ifEq b (address 4) no (ifEq (address (atEnd east j)) (address 1)
    (ifEq a (address 2) no (ifEq a (address 1) no
      (ifEq b (address 1) no (ifEq b (address 3) no yes)))) no)

theorem decideEntry_runs (east : Bool) (j : Fin 6) {yes no : Code} {k bound : ℕ}
    (bound' : s.size ≤ bound)
    (go : (if Eligible (journal init) east j then yes else no).Runs
      (packed s init) (packed t init) k bound) :
    (decideEntry east j yes no).Runs (packed s init) (packed t init) (k+6) bound := by
  have move {i k} (m : journal init i ≠ journal init k) :
      (packed s init).reg (address i) ≠ (packed s init).reg (address k) := by
    rwa [address_eq,address_eq]
  have eq {i k} (m : journal init i = journal init k) :
      (packed s init).reg (address i) = (packed s init).reg (address k) := by
    rwa [address_eq,address_eq]
  have cap : (packed s init).size ≤ bound := bound'
  by_cases nil : journal init (Cost.slot j 3) = journal init 4
  · rw [ite_eq_right (show ¬Eligible (journal init) east j from fun a => a.1 nil)] at go
    exact (ifEq_true (eq nil) go).mono (by omega) (max_le cap le_rfl)
  by_cases hit : journal init (atEnd east j) = journal init 1
  case neg =>
    rw [ite_eq_right (show ¬Eligible (journal init) east j from fun a => hit a.2.1)] at go
    exact (ifEq_false (move nil) (ifEq_false (move hit) go)).mono (by omega) (by omega)
  by_cases l : journal init (Cost.slot j 2) = journal init 2
  · rw [ite_eq_right (show ¬Eligible (journal init) east j from fun a => a.2.2.1 l)] at go
    exact (ifEq_false (move nil) (ifEq_true (eq hit) (ifEq_true (eq l) go))).mono
      (by omega) (by omega)
  by_cases a : journal init (Cost.slot j 2) = journal init 1
  · rw [ite_eq_right (show ¬Eligible (journal init) east j from fun p => p.2.2.2.1 a)] at go
    exact (ifEq_false (move nil) (ifEq_true (eq hit) (ifEq_false (move l) (ifEq_true (eq a) go)))).mono
      (by omega) (by omega)
  by_cases b : journal init (Cost.slot j 3) = journal init 1
  · rw [ite_eq_right (show ¬Eligible (journal init) east j from fun p => p.2.2.2.2.1 b)] at go
    exact (ifEq_false (move nil) (ifEq_true (eq hit) (ifEq_false (move l)
      (ifEq_false (move a) (ifEq_true (eq b) go))))).mono (by omega) (by omega)
  by_cases r : journal init (Cost.slot j 3) = journal init 3
  · rw [ite_eq_right (show ¬Eligible (journal init) east j from fun p => p.2.2.2.2.2 r)] at go
    exact (ifEq_false (move nil) (ifEq_true (eq hit) (ifEq_false (move l)
      (ifEq_false (move a) (ifEq_false (move b) (ifEq_true (eq r) go)))))).mono (by omega) (by omega)
  rw [ite_eq_left (show Eligible (journal init) east j from ⟨nil,hit,l,a,b,r⟩)] at go
  exact (ifEq_false (move nil) (ifEq_true (eq hit) (ifEq_false (move l)
    (ifEq_false (move a) (ifEq_false (move b) (ifEq_false (move r) go)))))).mono le_rfl (by omega)

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
