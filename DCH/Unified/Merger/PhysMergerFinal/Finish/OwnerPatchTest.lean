module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Caption
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CaptionBank
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceInput
import Mathlib.Tactic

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
namespace OwnerPatch
open Start.Ticket (caption atEnd Eligible Captured)
abbrev Bank := Store 896 10
abbrev Code := Routine 896 10
abbrev Key := Bool × Fin 6
abbrev Saved := Fin 64 → Word
variable {s t : Bank} {v : Saved} {g h f : Heap} {i : ℕ} {d : Bool} {j : Fin 6} {x : Data}

def log (s : Bank) : Saved := s.reg ∘ Fin.castAdd 832
def saved (i : Fin 32) : Fin 896 := Fin.castAdd 832 (Fin.castAdd 32 i)
def note (j : Fin 6) (k : Fin 4) := Fin.castAdd 832 (caption j k)
def enabled (v : Saved) (p : Key) := Eligible (v ∘ Fin.castAdd 32) p.1 p.2

def journal (s : Bank) := log s ∘ Fin.castAdd 32
def decideEntry (east : Bool) (j : Fin 6) (yes no : Code) : Code :=
  let a := saved (Cost.slot j 2)
  let b := saved (Cost.slot j 3)
  ifEq b (saved 4) no (ifEq (saved (atEnd east j)) (saved 1)
    (ifEq a (saved 2) no (ifEq a (saved 1) no
      (ifEq b (saved 1) no (ifEq b (saved 3) no yes)))) no)

theorem decideEntry_runs (east : Bool) (j : Fin 6) {yes no : Code} {k bound : ℕ}
    (bound' : s.size ≤ bound)
    (go : (if Eligible (journal s) east j then yes else no).Runs
      s t k bound) :
    (decideEntry east j yes no).Runs s t (k+6) bound := by
  have move {i k} (m : journal s i ≠ journal s k) :
      s.reg (saved i) ≠ s.reg (saved k) := by
    exact m
  have eq {i k} (m : journal s i = journal s k) :
      s.reg (saved i) = s.reg (saved k) := by
    exact m
  have cap : s.size ≤ bound := bound'
  by_cases nil : journal s (Cost.slot j 3) = journal s 4
  · rw [ite_eq_right (show ¬Eligible (journal s) east j from fun a => a.1 nil)] at go
    exact (ifEq_true (eq nil) go).mono (by omega) (max_le cap le_rfl)
  by_cases hit : journal s (atEnd east j) = journal s 1
  case neg =>
    rw [ite_eq_right (show ¬Eligible (journal s) east j from fun a => hit a.2.1)] at go
    exact (ifEq_false (move nil) (ifEq_false (move hit) go)).mono (by omega) (by omega)
  by_cases l : journal s (Cost.slot j 2) = journal s 2
  · rw [ite_eq_right (show ¬Eligible (journal s) east j from fun a => a.2.2.1 l)] at go
    exact (ifEq_false (move nil) (ifEq_true (eq hit) (ifEq_true (eq l) go))).mono
      (by omega) (by omega)
  by_cases a : journal s (Cost.slot j 2) = journal s 1
  · rw [ite_eq_right (show ¬Eligible (journal s) east j from fun p => p.2.2.2.1 a)] at go
    exact (ifEq_false (move nil) (ifEq_true (eq hit) (ifEq_false (move l) (ifEq_true (eq a) go)))).mono
      (by omega) (by omega)
  by_cases b : journal s (Cost.slot j 3) = journal s 1
  · rw [ite_eq_right (show ¬Eligible (journal s) east j from fun p => p.2.2.2.2.1 b)] at go
    exact (ifEq_false (move nil) (ifEq_true (eq hit) (ifEq_false (move l)
      (ifEq_false (move a) (ifEq_true (eq b) go))))).mono (by omega) (by omega)
  by_cases r : journal s (Cost.slot j 3) = journal s 3
  · rw [ite_eq_right (show ¬Eligible (journal s) east j from fun p => p.2.2.2.2.2 r)] at go
    exact (ifEq_false (move nil) (ifEq_true (eq hit) (ifEq_false (move l)
      (ifEq_false (move a) (ifEq_false (move b) (ifEq_true (eq r) go)))))).mono (by omega) (by omega)
  rw [ite_eq_left (show Eligible (journal s) east j from ⟨nil,hit,l,a,b,r⟩)] at go
  exact (ifEq_false (move nil) (ifEq_true (eq hit) (ifEq_false (move l)
    (ifEq_false (move a) (ifEq_false (move b) (ifEq_false (move r) go)))))).mono le_rfl (by omega)


end OwnerPatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
