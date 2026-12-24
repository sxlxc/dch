module
public import DCH.Unified.Merger.TwoPhaseEngine.MixedSweep
public import DCH.Unified.Merger.TwoPhaseEngine.MixedDrain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands CertRefine ColumnRay PerturbCmp Overlay Fusion Refine Refine.Stationary
open TieBookWrapper (Heap Split)
open scoped Classical

abbrev N := R_win + R_tp + R_tp
abbrev Wide := N + R_tp + R_tp + 1
abbrev WideMem := Store Wide 10
abbrev WideProgram := Routine Wide 10

def route : Fin (Stationary.width + 1) ↪ Fin Wide where
  toFun i := ⟨if i.val < R_tp then R_win + i.val else R_win + R_tp + i.val,by
    have := i.isLt
    unfold Wide N Stationary.width at *
    split <;> omega⟩
  inj' := by
    intro i j eq
    have e := congrArg Fin.val eq
    simp only at e
    apply Fin.ext
    split_ifs at e <;> omega

def widen (s : SweepState) (a b : Contact.Bank) (w : Word) : WideMem :=
  ((s.extend a).extend b).extend (fun _ : Fin 1 => w)

def liftSweep (p : SweepCode) : WideProgram := ((p.bank R_tp).bank R_tp).bank 1

variable {a b : Contact.Bank} {w : Word} {v : Opening.Mem} {y z : State}
  {start finish : SweepState} {k cap : ℕ}

theorem liftSweep_runs {p : SweepCode} (run : p.Runs start finish k cap) :
    (liftSweep p).Runs (widen start a b w) (widen finish a b w) k cap :=
  ((p.bank R_tp).bank R_tp).bank_runs _ ((p.bank R_tp).bank_runs _ (p.bank_runs _ run))

def mid (v : Opening.Mem) (y z : State) (a b : Contact.Bank) (w : Word) :=
  widen (Mixed.state v y z) a b w

theorem primary_route (j : Fin R_tp) :
    route (reg j) = Fin.castAdd 1 (Fin.castAdd R_tp (Fin.castAdd R_tp
      (Fin.castAdd R_tp (Banks.right R_win R_tp j)))) := by
  apply Fin.ext
  change (if j.val < R_tp then _ else _) = _
  rw [ite_eq_left j.isLt]
  rfl

theorem middle_route (j : Fin R_tp) :
    route (Fin.castAdd 1 (middle j)) = Fin.castAdd 1 (Fin.castAdd R_tp (Banks.right N R_tp j)) := by
  apply Fin.ext
  change (if R_tp+j.val < R_tp then _ else _) = _
  rw [ite_eq_right (by omega)]
  exact (Nat.add_assoc _ _ _).symm

theorem back_route (j : Fin R_tp) :
    route (Fin.castAdd 1 (Banks.right (R_tp+R_tp) R_tp j)) =
      Fin.castAdd 1 (Banks.right (N+R_tp) R_tp j) := by
  apply Fin.ext
  change (if R_tp+R_tp+j.val < R_tp then _ else _) = _
  rw [ite_eq_right (by omega)]
  change R_win+R_tp+(R_tp+R_tp+j.val) = N+R_tp+j.val
  unfold N
  omega

theorem last_route (j : Fin 1) :
    route (Banks.right Stationary.width 1 j) = Banks.right (N+R_tp+R_tp) 1 j := by
  apply Fin.ext
  change (if Stationary.width+j.val < R_tp then _ else _) = _
  rw [ite_eq_right (by unfold Stationary.width;omega)]
  change R_win+R_tp+(Stationary.width+j.val) = N+R_tp+R_tp+j.val
  unfold N Stationary.width
  omega

theorem gather : RegisterMap.gather route (mid v y z a b w) = load ⟨y.reg,z.heap⟩ a b w := by
  apply (Store.mk.injEq ..).mpr
  refine ⟨?_,rfl⟩
  funext i
  change (mid v y z a b w).reg (route i) = _
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · refine Fin.addCases (fun u => ?_) (fun u => ?_) k
      · erw [primary_route u]
        simp only [packScan,mid,widen,Mixed.state,Store.extend,Banks.store,Fin.addCases_left]
        exact Fin.addCases_right ..
      erw [middle_route u]
      simp only [packScan,mid,widen,Store.extend,Fin.addCases_left,Fin.addCases_right];exact Fin.addCases_right ..
    erw [back_route k]
    simp only [packScan,mid,widen,Store.extend,Fin.addCases_left,Fin.addCases_right];exact Fin.addCases_right ..
  erw [last_route j]
  simp only [packScan,mid,widen,Store.extend,Fin.addCases_right];exact Fin.addCases_right ..

end DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
