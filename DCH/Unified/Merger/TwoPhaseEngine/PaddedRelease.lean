module
public import DCH.Unified.Merger.TwoPhaseEngine.ReleasePair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}

open ColumnRay DCH.Unified.JoinDelete FingerTree24Mut
variable {t : State} {l h o : Heap} {v : ColumnRay.Window} {q z : ℕ}

theorem releasePaddedPair_runs (pair : Exact.Pair t v l h q z)
    (heap : t.heap = l ∪ h ∪ o) (dl : l.Disjoint h) (df : (l ∪ h).Disjoint o) :
    ∃ u k, releasePair.Runs t u k t.size ∧ Hardware.Audited releasePair t u k t.size ∧
      u.heap = o ∧ saved u = saved t ∧ k ≤ C_col_free*(2+v.all.length)+1 := by
  obtain ⟨a,b⟩ := rows_disjoint_union_left.mp df
  obtain ⟨g,m,p,_,left⟩ := pair.1.model
  obtain ⟨n,r,w,_,right⟩ := pair.2.model
  obtain ⟨u,go,hp,keep⟩ := releaseArm_runs left
    ⟨heap.trans Finmap.union_assoc,rows_disjoint_union_right.mpr ⟨dl,a⟩⟩
  have same : bankRegs u = bankRegs t := funext fun _ => congrFun keep _
  rw [←same] at right
  obtain ⟨y,free,out,bank⟩ := releaseArm_runs right ⟨hp,b⟩
  have run := (Routine.seq_runs (port 27) go free).mono le_rfl (max_le le_rfl go.output_size)
  exact ⟨y,_,run,Hardware.audited run,out,bank.trans keep,by
    simp only [ColumnRay.Window.all,p.parts,w.parts,List.length_append,C_col_free];omega⟩

def paddedLifetime : Machine := .seq (port 27) buildPaddedRoutine releasePaddedRoutine

def PaddedLifetime (s : State) (vs : List Loc) :=
  ∃ u o q t k, buildPaddedRoutine.Runs s u k (s.size + C_col_space*(1+vs.length)) ∧
    Split u.heap o s.heap ∧ Padded u vs q o ∧ k + reserve vs.length q ≤ paddedRate*(1+vs.length) ∧
    releasePaddedRoutine.Runs u t (C_col_free*(1+vs.length)) u.size ∧
    Hardware.Audited paddedLifetime s t ((paddedRate+C_col_free+1)*(1+vs.length))
      (s.size+C_col_space*(1+vs.length)) ∧ t.heap = s.heap

theorem paddedLifetime_runs {vs : List Loc} (built : PaddedBuilt t vs vs.length) :
    PaddedLifetime t vs := by
  obtain ⟨u,a,y,k,build,hp,sep,tree,bill⟩ := built
  obtain ⟨w,free,out⟩ := releasePaddedRoutine_runs tree hp sep
  refine ⟨u,a,y,w,k,build,⟨hp,sep⟩,tree,bill,free,Hardware.audited ?_,out⟩
  exact (Routine.seq_runs (port 27) build free).mono (by rw [Nat.add_mul,Nat.add_mul];omega)
    (max_le le_rfl build.output_size)

end DCH.Unified.Merger.TwoPhaseEngine
