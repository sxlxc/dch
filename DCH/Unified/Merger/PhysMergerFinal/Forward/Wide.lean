module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Sweep
public import DCH.Unified.Merger.TwoPhaseEngine.Resume
import Mathlib.Tactic

/-! Borrow the first forty-one registers of the earlier opening phase
while retaining the padded patch in its own bank. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap Split)
open Mixed.Sweep (Wide WideMem WideProgram mid widen)
open scoped Classical

variable {a b c e : Contact.Bank} {v : Opening.Mem} {y t u : State} {y₀ : State}
  {z : Aux} {r : Scratch} {k cap : ℕ} {p : Hardware}


theorem prefix_space : 41 ≤ R_win := by unfold R_win;omega

def wideMap : Fin Device ↪ Fin Wide where
  toFun i := ⟨if i.val < R_tp then R_win + i.val else
      if i.val < N then R_win + R_tp + i.val else i.val-N,by
    have := i.isLt
    have := prefix_space
    unfold Wide Mixed.Sweep.N Device Width N at *
    split_ifs <;> omega⟩
  inj' := by
    intro i j eq
    have := prefix_space
    have h := congrArg Fin.val eq
    simp only at h
    apply Fin.ext
    unfold Device Width N at *
    split_ifs at h <;> omega

def firstReg (i : Fin R_win) := Fin.castAdd 1 (Fin.castAdd R_tp (Fin.castAdd R_tp
  (Fin.castAdd R_tp (Fin.castAdd R_tp i))))

theorem primary_map (j : Fin R_tp) :
    wideMap (pin j) = Fin.castAdd 1 (Fin.castAdd R_tp (Fin.castAdd R_tp
      (Fin.castAdd R_tp (Banks.right R_win R_tp j)))) := by
  apply Fin.ext
  change (if j.val < R_tp then _ else _) = _
  rw [ite_eq_left j.isLt]
  rfl

theorem middle_map (j : Fin R_tp) :
    wideMap (reg (main (middle j))) = Fin.castAdd 1 (Fin.castAdd R_tp
      (Banks.right Mixed.Sweep.N R_tp j)) := by
  apply Fin.ext
  change (if R_tp+j.val < R_tp then R_win+(R_tp+j.val) else if R_tp+j.val < N then R_win+R_tp+(R_tp+j.val) else R_tp+j.val-N) = Mixed.Sweep.N+j.val
  unfold Mixed.Sweep.N N
  split_ifs <;> omega

theorem back_map (j : Fin R_tp) :
    wideMap (reg (main (Banks.right (R_tp+R_tp) R_tp j))) =
      Fin.castAdd 1 (Banks.right (Mixed.Sweep.N+R_tp) R_tp j) := by
  apply Fin.ext
  change (if R_tp+R_tp+j.val < R_tp then _ else
      if R_tp+R_tp+j.val < N then R_win+R_tp+(R_tp+R_tp+j.val) else R_tp+R_tp+j.val-N) = Mixed.Sweep.N+R_tp+j.val
  unfold Mixed.Sweep.N N
  split_ifs <;> omega

theorem place {w : Word} :
    ∃ v', RegisterMap.store wideMap (mid v y u a b w).reg (load t c e z r) =
      mid v' t ⟨u.reg,t.heap⟩ c e w := by
  let src := mid v y u a b w
  let out := RegisterMap.store wideMap src.reg (load t c e z r)
  let prev : Opening.Mem := ⟨out.reg ∘ firstReg,∅⟩
  refine ⟨prev,?_⟩
  let dst := mid prev t (⟨u.reg,t.heap⟩ : State) c e w
  have on (j) : out.reg (wideMap j) = (load t c e z r).reg j := RegisterMap.inside ..
  apply (Store.mk.injEq ..).mpr
  refine ⟨?_,rfl⟩
  funext i
  change out.reg i = dst.reg i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) l
        · refine Fin.addCases (fun n => ?_) (fun n => ?_) m
          · change out.reg (firstReg n) = _
            simp only [dst,mid,widen,Mixed.state,Banks.store,Store.extend,Fin.addCases_left]
            rfl
          have same := on (pin n)
          rw [primary_map,get] at same
          erw [same]
          simp only [dst,mid,widen,Mixed.state,Banks.store,Store.extend,Fin.addCases_left]
          symm;exact Fin.addCases_right ..
        change RegisterMap.words wideMap src.reg (load t c e z r).reg _ = _
        rw [RegisterMap.outside]
        · simp only [src,dst,mid,widen,Mixed.state,Banks.store,Store.extend,Fin.addCases_left,
            Fin.addCases_right]
        intro i eq
        have bad := congrArg Fin.val eq
        have := prefix_space
        change (if i.val < R_tp then R_win+i.val else
          if i.val < N then R_win+R_tp+i.val else i.val-N) = R_win+R_tp+m.val at bad
        unfold Device Width N at *
        split_ifs at bad <;> omega
      have same := on (reg (main (middle l)))
      rw [middle_map,load,state_main] at same
      erw [same]
      simp only [dst,mid,widen,packScan,Store.extend,Fin.addCases_left,Fin.addCases_right]
      simp [middle,Banks.right];exact Fin.addCases_right ..
    have same := on (reg (main (Banks.right (R_tp+R_tp) R_tp k)))
    rw [back_map,load,state_main] at same
    erw [same]
    simp only [dst,mid,widen,packScan,Store.extend,Fin.addCases_left,Fin.addCases_right]
    exact Fin.addCases_right ..
  change RegisterMap.words wideMap src.reg (load t c e z r).reg _ = _
  rw [RegisterMap.outside]
  · simp only [src,dst,mid,widen,Store.extend,Fin.addCases_right]
  intro i eq
  have bad := congrArg Fin.val eq
  have := prefix_space
  change (if i.val < R_tp then R_win+i.val else
    if i.val < N then R_win+R_tp+i.val else i.val-N) = Mixed.Sweep.N+R_tp+R_tp+j.val at bad
  unfold Device Width N Mixed.Sweep.N at *
  split_ifs at bad <;> omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
