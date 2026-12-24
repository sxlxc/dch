module
public import DCH.Unified.Merger.TwoPhaseEngine.Lifetime
public import DCH.Unified.Merger.TwoPhaseEngine.Input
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

open TaggedLane Ranked ColumnRay FingerTree24SplitJoin

/-- The two ports name tagged nodes, including both guards. The exclusive
stop is read from the right guard before entering the collector. -/
def patchStart (scan : ReachableScan D r I J K G u b flip p xs f s) :=
  ((SearchBounds.phaseView scan.t).put (port 31) (.ptr scan.patch.west.node)).put
    (port 30) (.ptr scan.patch.east.node)

def patchRoutine : Machine :=
  .seq (port 27) (DCH.Unified.JoinDelete.rRead (port 30) 4 (port 30)) Ranked.buildRoutine

theorem patchRoutine_runs (scan : ReachableScan D r I J K G u b flip p xs f s) :
    let start := patchStart scan
    ∃ t h q k, patchRoutine.Runs start t k (scan.t.size+2*(3+xs.length)) ∧
      Split t.heap h scan.t.heap ∧ saved t = saved (SearchBounds.phaseView scan.t) ∧
      Rep ((low t).reg 0) ((low t).reg 24) ((low t).reg 25)
        (entriesFrom 0 scan.patch.rows) q h ∧
      k + reserve (2+xs.length) q ≤ 2 + buildRate*(3+xs.length) := by
  intro start
  obtain ⟨j,path⟩ := (scan.scan.paths b).2.1
  let patch := scan.patch
  have eq : scan.data.lane b = (patch.pre ++ patch.west::patch.fresh) ++ patch.east::patch.post :=
    by simpa using patch.cut
  obtain ⟨_,_,_,_,lk⟩ := TaggedLane.read path eq
  let u := start.put (port 30) (after patch.post)
  have read : (DCH.Unified.JoinDelete.rRead (port 30) 4 (port 30)).Runs start u 1 start.size :=
    DCH.Unified.JoinDelete.rRead_runs start _ _ _ (by simp [start,patchStart,Store.put,patch]) lk
  have ptr : (low u).reg 31 = after (patch.rows ++ patch.post) := by
    rw [Fusion.reg_low]
    simp only [u,start,patchStart,Store.put,Function.update_of_ne
      (Fusion.ports (i:=31) (j:=30) (by decide)),Function.update_self]
    rfl
  have stop : (low u).reg 30 = after patch.post := by rw [Fusion.reg_low];simp [u,Store.put]
  obtain ⟨t,h,q,k,go,sp,keep,rep,cost⟩ := buildRoutine_runs (s:=u) path patch.contiguous ptr stop
  have run := Routine.seq_runs (port 27) read go
  have len : patch.rows.length = 2+xs.length := patch.length
  rw [len] at cost run
  refine ⟨t,h,q,_,run.mono le_rfl ?_,sp,?_,rep,?_⟩
  · change max scan.t.size (scan.t.size+2*(1+(2+xs.length))) ≤ _
    omega
  · rw [keep]
    funext i
    simp [u,start,patchStart,Fusion.reg_saved,Store.put,apart]
  rw [show 3+xs.length = 1+(2+xs.length) by omega]
  omega

def patchLifetime : Machine := .seq (port 27) patchRoutine releaseColumnTreeRoutine

theorem patchLifetime_runs (scan : ReachableScan D r I J K G u b flip p xs f s) :
    ∃ t k, patchLifetime.Runs (patchStart scan) t k (scan.t.size+C_tp_space*(1+xs.length)) ∧
      Hardware.Audited patchLifetime (patchStart scan) t k (scan.t.size+C_tp_space*(1+xs.length)) ∧
      t.heap = scan.t.heap ∧ k ≤ (3+3*(buildRate+C_col_free))*(1+xs.length) := by
  obtain ⟨u,h,q,k,go,sp,_,rep,bill⟩ := patchRoutine_runs scan
  obtain ⟨t,free,hp⟩ := releaseColumnTreeRoutine_runs (s:=u) rep sp.eq sp.sep
  have space : scan.t.size+2*(3+xs.length) ≤ scan.t.size+C_tp_space*(1+xs.length) := by
    unfold C_tp_space;omega
  have call := (Routine.seq_runs (port 27) go free).mono le_rfl
    ((max_le le_rfl go.output_size).trans space)
  refine ⟨t,_,call,Hardware.audited call,hp,?_⟩
  rw [Ranked.length,scan.patch.length]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at bill ⊢
  omega

end DCH.Unified.Merger.TwoPhaseEngine
