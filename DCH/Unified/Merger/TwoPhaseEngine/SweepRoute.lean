module
public import DCH.Unified.Merger.TwoPhaseEngine.SweepBanks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands CertRefine ColumnRay PerturbCmp Overlay Fusion Refine Refine.Stationary
open TieBookWrapper (Heap Split)
open scoped Classical

variable {a b c e : Contact.Bank} {w u : Word} {v : Opening.Mem} {y z t : State}
  {k cap : ℕ} {p : Routine₁}

theorem place :
    RegisterMap.store route (mid v y z a b w).reg (load t c e u) =
      mid v t ⟨z.reg,t.heap⟩ c e u := by
  let src := mid v y z a b w
  let dst := mid v t ⟨z.reg,t.heap⟩ c e u
  have on (j) : RegisterMap.words route src.reg (load t c e u).reg (route j) =
      dst.reg (route j) := by
    rw [RegisterMap.inside]
    have eq : RegisterMap.gather route dst = load t c e u := gather
    exact congrArg (fun s => s.reg j) eq.symm
  apply (Store.mk.injEq ..).mpr
  refine ⟨?_,rfl⟩
  funext i
  change RegisterMap.words route src.reg (load t c e u).reg i = dst.reg i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) l
        · refine Fin.addCases (fun n => ?_) (fun n => ?_) m
          · rw [RegisterMap.outside]
            · simp only [src,dst,mid,widen,Mixed.state,Banks.store,Store.extend,Fin.addCases_left]
            intro j eq
            have bad := congrArg Fin.val eq
            change (if j.val < R_tp then R_win+j.val else R_win+R_tp+j.val) = n.val at bad
            split at bad <;> omega
          have same := on (reg n)
          rw [primary_route] at same
          exact same
        rw [RegisterMap.outside]
        · simp only [src,dst,mid,widen,Mixed.state,Banks.store,Store.extend,Fin.addCases_left,
            Fin.addCases_right]
        intro j eq
        have bad := congrArg Fin.val eq
        change (if j.val < R_tp then R_win+j.val else R_win+R_tp+j.val) = R_win+R_tp+m.val at bad
        split at bad <;> omega
      have same := on (Fin.castAdd 1 (middle l))
      rw [middle_route] at same
      exact same
    have same := on (Fin.castAdd 1 (Banks.right (R_tp+R_tp) R_tp k))
    rw [back_route] at same
    exact same
  have same := on (Banks.right Stationary.width 1 j)
  rw [last_route] at same
  exact same

theorem route_runs (go : p.Runs (load ⟨y.reg,z.heap⟩ a b w) (load t c e u) k cap) :
    (RegisterMap.program p route).Runs (mid v y z a b w) (mid v t ⟨z.reg,t.heap⟩ c e u) k cap := by
  have run := RegisterMap.runs p route (mid v y z a b w).reg go
  rw [place,place] at run
  exact run

end DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
