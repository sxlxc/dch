module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Wide
import Mathlib.Tactic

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


open Mixed.Sweep (enter liftSweep)
open FingerTree24Mut (Step)
variable {w : Word} {d : Bool} {o rest : Heap} {vs : List Loc} {q : ℕ}

theorem gather (v : Opening.Mem) (y u : State) (a b : Contact.Bank) (w : Word) :
    ∃ z r, RegisterMap.gather wideMap (mid v y u a b w) = load ⟨y.reg,u.heap⟩ a b z r := by
  let src := mid v y u a b w
  let dev := RegisterMap.gather wideMap src
  let r := dev.extra (R:=Width) (K:=32)
  let z := (dev.base (R:=Width) (K:=32)).extra (R:=N) (K:=9)
  refine ⟨z,r,?_⟩
  apply (Store.mk.injEq ..).mpr
  refine ⟨?_,rfl⟩
  funext i
  change src.reg (wideMap i) = _
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) l
        · erw [primary_map m]
          refine Eq.trans ?_ (get ⟨y.reg,u.heap⟩ a b z r m).symm
          simp only [src,mid,widen,Mixed.state,Store.extend,Banks.store,Fin.addCases_left]
          exact Fin.addCases_right ..
        erw [middle_map m]
        refine Eq.trans ?_ (state_main (packScan ⟨y.reg,u.heap⟩ a b) z r (middle m)).symm
        simp only [src,mid,widen,packScan,middle,Store.extend,Fin.addCases_left]
        exact (Banks.right_reg _ _ _ m).trans (Banks.right_reg _ _ _ m).symm
      erw [back_map l]
      refine Eq.trans ?_ (state_main (packScan ⟨y.reg,u.heap⟩ a b) z r
        (Banks.right (R_tp+R_tp) R_tp l)).symm
      simp only [src,mid,widen,packScan,Store.extend,Fin.addCases_left]
      exact (Banks.right_reg ((Mixed.state v y u).extend a).reg b u.heap l).trans
        (Banks.right_reg (y.extend a).reg b u.heap l).symm
    exact (state_aux _ z r k).symm
  exact (state_scratch _ z r j).symm

def prelude (d : Bool) : Hardware :=
  .seq guard (bank (Mixed.Sweep.init.toRoutine (port 27))) (sweep d)

def resume (d : Bool) : WideProgram := .seq (wideMap guard)
  (RegisterMap.program (prelude d) wideMap) (liftSweep (releasePatchAfter (.skip _ _)))

theorem resume_runs {z' : Aux} {r' : Scratch}
    (init : RegisterMap.gather wideMap (mid v y u a b w) = load ⟨y.reg,u.heap⟩ a b z r)
    (run : (sweep d).Runs (load (enter y u) a b z r) (load t c e z' r') k cap)
    (part : Split t.heap o rest) (pad : Padded u vs q o) :
    ∃ v' last, (resume d).Runs (mid v y u a b w) (mid v' t last c e w)
      (14 + k + C_col_free*(1+vs.length)) cap ∧ last.heap = rest := by
  have load_ : (Mixed.Sweep.init.toRoutine (port 27)).Runs ⟨y.reg,u.heap⟩ (enter y u) 11 u.size :=
    (Step.sound _ _ rfl).1
  have call : (prelude d).Runs (load ⟨y.reg,u.heap⟩ a b z r) (load t c e z' r') (12+k) cap :=
    (Routine.seq_runs _ (bank_runs a b z r load_) run).mono le_rfl (max_le run.input_size le_rfl)
  have first := RegisterMap.runs (prelude d) wideMap (mid v y u a b w).reg call
  rw [←init,RegisterMap.store_gather] at first
  obtain ⟨v',eq⟩ := place (v:=v) (y:=y) (u:=u) (a:=a) (b:=b) (w:=w) (t:=t) (c:=c) (e:=e)
    (z:=z') (r:=r')
  rw [eq] at first
  obtain ⟨last,free,_,hp⟩ := releasePatchAfter_runs (v:=Banks.store v'.reg t.reg rest)
    (z:=⟨u.reg,t.heap⟩) (Routine.skip_runs _) part pad
  have tail : (liftSweep (releasePatchAfter (.skip _ _))).Runs (mid v' t ⟨u.reg,t.heap⟩ c e w)
      (mid v' t last c e w) (0+1+C_col_free*(1+vs.length)) t.size := by
    unfold mid Mixed.state
    rw [hp]
    exact Mixed.Sweep.liftSweep_runs free
  exact ⟨_,_,(Routine.seq_runs _ first tail).mono (by omega) (max_le le_rfl run.output_size),hp⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
