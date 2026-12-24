module

public import DCH.Hull.ChartEpochBoundary
import Mathlib.Tactic

/-! Execute a fixed epoch insertion, advance its clock and branch on
the actual comparison result. Only the boundary branch runs the
rebuild routine. The extra two clock registers survive both calls. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Boundary
open PointerMachine
open scoped Classical

variable {K n j clock cap : ℕ}

def enlarge (P : Routine (9+K) 6) : Routine (9+(K+2)) 6 :=
  .seq (port 0) ((double K).routine 6) (linkedEdit P)

def roll (P Q : Routine (9+K) 6) : Routine (9+(K+2)) 6 :=
  .seq (port 0) (linkedEdit P) (.seq (port 0) ((advance K).code (port 0))
    (.branch (full K) (enlarge Q) (.skip _ _)))

def level (n j : ℕ) := if n+1=2^(j+1) then j+1 else j

theorem runs {P Q : Routine (9+K) 6} {s : Wide K} {t : Memory K 6}
    (old : Clock (counts s) n j) (inserted : P.Runs (narrow s) t clock cap)
    (result : Memory K 6 → ℕ → Prop)
    (retain : n+1≠2^(j+1) → result t 0)
    (rebuild : n+1=2^(j+1) → ∀ u : Memory K 6, u.extra=t.extra → u.heap=t.heap →
      ∃ v k, Q.Runs u v k cap ∧ result v k) :
    ∃ z v k, (roll P Q).Runs s z (clock+12+k) cap ∧
      z.heap=v.heap ∧ retained (K:=K) (L:=2) z=v.extra ∧
      Clock (counts z) (n+1) (level n j) ∧ result v k := by
  obtain ⟨a,go,ha,ra,ca,_⟩ := linkedEdit_runs inserted
  obtain ⟨b,step,hb,rb,cb⟩ := advance_runs a (ca.symm ▸ old)
  have bound := go.output_size
  have fit := step.output_size.trans bound
  have chk := test b cb
  by_cases edge : n+1=2^(j+1)
  · rw [decide_eq_true edge] at chk
    obtain ⟨c,more,hc,rc,cc⟩ := double_runs b cb
    obtain ⟨v,k,run,ends⟩ := rebuild edge (narrow c) (rc.trans (rb.trans ra))
      (hc.trans (hb.trans ha))
    obtain ⟨z,finish,hz,rz,cz,_⟩ := linkedEdit_runs (s:=c) run
    have grow := Routine.seq_runs (port 0) more finish
    have branch := Routine.branch_runs (P:=enlarge Q) (Q:=Routine.skip ..) chk grow
    have all_ := Routine.seq_runs (port 0) go (Routine.seq_runs (port 0) step branch)
    refine ⟨z,v,k,all_.mono (by omega) (by simp [bound,fit]),hz,rz,?_,ends⟩
    rw [cz,level,ite_eq_left edge]
    exact cc
  · rw [decide_eq_false edge] at chk
    have branch := Routine.branch_runs (P:=enlarge Q) (Q:=Routine.skip ..) chk (Routine.skip_runs b)
    have all_ := Routine.seq_runs (port 0) go (Routine.seq_runs (port 0) step branch)
    refine ⟨b,t,0,all_.mono (by omega) (by simp [bound,fit]),
      hb.trans ha,rb.trans ra,?_,retain edge⟩
    rw [level,ite_eq_right edge]
    exact cb

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Boundary
