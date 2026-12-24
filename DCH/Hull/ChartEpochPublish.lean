module

public import DCH.Hull.ChartEpochCounters
import Mathlib.Tactic

/-! Place the epoch's edit routines in the first register bank. The
additional private counters survive arbitrary calls to those routines.
The only deletion results supplied by a callee are the two list heads
needed when retiring the old index. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch
open PointerMachine HeapFrame
open scoped Classical

variable {K b n cost peak : ℕ}

def narrow (s : Wide K) : Memory K 6 := RegisterMap.gather (editLayout K 2) s

theorem narrow_argument {s : Wide K} {p : Point} (arg : Argument s p) :
    Argument (narrow s) p := arg

def linkedEdit (P : Routine (9+K) 6) := RegisterMap.program P (editLayout K 2)

theorem linkedEdit_runs {P : Routine (9+K) 6} {s : Wide K} {t : Memory K 6}
    (call : P.Runs (narrow s) t cost peak) :
    ∃ u, (linkedEdit P).Runs s u cost peak ∧ u.heap=t.heap ∧
      retained (K:=K) (L:=2) u=t.extra ∧ counts u=counts s ∧
      ∀ i,u.reg (port i)=t.reg (port i) := by
  have run := RegisterMap.runs P (editLayout K 2) s.reg call
  unfold narrow at run
  rw [RegisterMap.store_gather] at run
  refine ⟨_,run,rfl,funext fun i => RegisterMap.inside _ s.reg t.reg (Fin.natAdd 9 i),
    funext fun j => RegisterMap.outside _ s.reg t.reg (fun i => not_counter i j),?_⟩
  exact fun i => RegisterMap.inside (editLayout K 2) s.reg t.reg (port i)

def adding (P : Routine (9+K) 6) : Routine (9+(K+2)) 6 :=
  .seq (port 0) (linkedEdit P) ((grow K).code (port 0))

def removing (P : Routine (9+K) 6) : Routine (9+(K+2)) 6 :=
  .seq (port 0) (linkedEdit P) ((shrink K).code (port 0))

theorem adding_runs {P : Routine (9+K) 6} {s : Wide K} {t : Memory K 6}
    (old : Counted (counts s) b n) (call : P.Runs (narrow s) t cost peak) :
    ∃ u, (adding P).Runs s u (cost+10) peak ∧ u.heap=t.heap ∧
      retained (K:=K) (L:=2) u=t.extra ∧ Counted (counts u) (b+1) (n+1) := by
  obtain ⟨m,run,heap,private_,counters,_⟩ := linkedEdit_runs call
  obtain ⟨u,go,same,keep,now⟩ := grow_runs m (counters.symm ▸ old)
  refine ⟨u,(Routine.seq_runs (port 0) run go).mono le_rfl ?_,
    same.trans heap,keep.trans private_,now⟩
  exact max_le le_rfl run.output_size

theorem removing_runs {P : Routine (9+K) 6} {s : Wide K} {t : Memory K 6}
    (old : Counted (counts s) (b+1) n) (call : P.Runs (narrow s) t cost peak) :
    ∃ u, (removing P).Runs s u (cost+9) peak ∧ u.heap=t.heap ∧
      retained (K:=K) (L:=2) u=t.extra ∧ Counted (counts u) b n ∧
      u.reg (port 3)=.scalar b ∧ u.reg (port 4)=.scalar n ∧
      ∀ h B,Retire h t B → Retire h u B := by
  obtain ⟨m,run,heap,private_,counters,ports⟩ := linkedEdit_runs call
  obtain ⟨u,go,same,keep,now,left,right,live,all⟩ := shrink_runs m (counters.symm ▸ old)
  refine ⟨u,(Routine.seq_runs (port 0) run go).mono le_rfl (max_le le_rfl run.output_size),
    same.trans heap,keep.trans private_,now,left,right,?_⟩
  rintro h B ⟨⟨ps,points,nd,visited⟩,xs,spine,uniq,seen,head⟩
  exact ⟨⟨ps,by rw [live,ports];exact points,nd,visited⟩,xs,spine,uniq,seen,
    by rw [all,ports];exact head⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch
