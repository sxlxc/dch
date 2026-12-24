module
public import DCH.Unified.Merger.TwoPhaseEngine.CellSwap
public import DCH.Unified.Merger.TwoPhaseEngine.SplitShoot
public import DCH.Unified.Merger.TwoPhaseEngine.OrderedPatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Refine
open Archive
open SplitterFast (fastSplitter)
variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
  {x : Data} {sd : Bool} {τ : Params} {s t u : State} {g : Heap} {w : Word}
  {n k limit : ℕ}

abbrev Scratch := Fin (R_win+R_tp) → Word
abbrev Code := Routine (R_tp+(R_win+R_tp)) 10
def main (i : Fin R_tp) := Fin.castAdd (R_win+R_tp) i
def packed (s : State) (a : Scratch) := Banks.store s.reg a s.heap
def rayBank := Banks.right R_win R_tp
def rays : Code := Banks.feed (.skip _ _) (RegisterMap.program shootSplit rayBank)
  (port 0) (rayBank (port 0))
def descend : Code := .seq (main (port 27)) rays (swapTop.bank (R_win+R_tp))
def cellBody : Code := .seq (main (port 27)) (popProbe.bank (R_win+R_tp))
  (ifEq (main (port 0)) (main (slot (arg 8))) (.skip _ _) descend)

end Refine

open Refine

def refineCellRoutine : Code :=
  repeatWhileNeq (main (port 0)) (main (slot (arg 9))) (main (port 27)) cellBody

namespace Refine
variable {s t u : State} {j : Job S T H} {l r : ColumnRay.Shot} {i : ℕ}
  {c : PointCertificate S T H}

theorem Fork.fire {lo hi : Line} (fork : Fork s t j w g n i l r) (a : Scratch)
    (aim : Aim x sd τ c t.heap l r k lo hi) :
    ∃ y : State, ∃ b : Scratch, rays.Runs (packed t a) (packed y b) (3+rayCost k) t.size ∧
      y.reg = t.reg ∧ Landed x sd τ c t.heap l r y.heap ∧ Guarded x sd τ c l r y.heap ∧
      y.heap.lookup l.line.addr = some (lineRow lo) ∧ y.heap.lookup r.line.addr = some (lineRow hi) := by
  obtain ⟨u,_,_,br,_⟩ := fork
  let start := Store.put (⟨a,t.heap⟩ : Store (R_win+R_tp) 10) (rayBank (port 0)) (t.reg (port 0))
  have hd : (RegisterMap.gather rayBank start).reg (port 0) = .ptr l.site.addr := by
    simp only [RegisterMap.gather,Function.comp_apply,start,Store.put,Function.update_self]
    exact br.head
  obtain ⟨v,go,out⟩ := br.shoot (s:=RegisterMap.gather rayBank start) rfl hd aim
  have step := RegisterMap.runs shootSplit rayBank start.reg go
  rw [RegisterMap.store_gather] at step
  have call := Banks.feed_runs (port 0) (rayBank (port 0)) (Routine.skip_runs t) step
  exact ⟨⟨t.reg,v.heap⟩,_,call.mono (by omega) (max_le le_rfl (max_le le_rfl le_rfl)),rfl,out⟩

theorem close_body (a : Scratch) (go : popProbe.Runs s t (k+64) limit)
    (eq : t.reg (port 0) = t.reg (slot (arg 8))) :
    cellBody.Runs (packed s a) (packed t a) (k+66) limit := by
  have e : (packed t a).reg (main (port 0)) = (packed t a).reg (main (slot (arg 8))) := by
    simp [packed,main,eq]
  have last := ifEq_true (Q:=descend) e (Routine.skip_runs _)
  exact (Routine.seq_runs _ (popProbe.bank_runs a go) last).mono le_rfl
    (max_le le_rfl (max_le go.output_size go.output_size))

theorem split_body {v : State} (a b : Scratch) (go : popProbe.Runs s t (k+64) limit)
    (ne : t.reg (port 0) ≠ t.reg (slot (arg 8)))
    (fire : rays.Runs (packed t a) (packed u b) (3+rayCost n) t.size)
    (swap : swapTop.Runs u v 9 u.size) :
    cellBody.Runs (packed s a) (packed v b) (k+79+rayCost n) limit := by
  have e : (packed t a).reg (main (port 0)) ≠ (packed t a).reg (main (slot (arg 8))) := by
    simp [packed,main,ne]
  have both : descend.Runs (packed t a) (packed v b) (3+rayCost n+1+9) t.size :=
    (Routine.seq_runs _ fire (swapTop.bank_runs b swap)).mono le_rfl (max_le le_rfl fire.output_size)
  have last := ifEq_false (P:=.skip _ _) e both
  exact (Routine.seq_runs _ (popProbe.bank_runs a go) last).mono (by omega)
    (max_le le_rfl (max_le go.output_size go.output_size))

theorem Source.enter {a b : Scratch} {n' : ℕ} (src : Source x sd τ s j w g n)
    (body : cellBody.Runs (packed s a) (packed t b) n' limit) :
    LoopRunsTo refineCellRoutine (packed s a) (packed t b) (n'+2) limit := by
  have ne : (packed s a).reg (main (port 0)) ≠ (packed s a).reg (main (slot (arg 9))) := by
    have z : s.reg (slot (arg 9)) = .nil := src.zero
    simp [packed,main,z,src.head]
  exact (whileNeq_step_to ne body).mono le_rfl (max_le (max_le body.input_size le_rfl)
    body.output_size)

end Refine

end DCH.Unified.Merger.TwoPhaseEngine
