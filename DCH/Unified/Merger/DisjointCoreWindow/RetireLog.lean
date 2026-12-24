module
public import DCH.Unified.Merger.DisjointCoreWindow.RetireOne
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open TieBookWrapper (Mem)

/-- Every change in the log names one fresh retirement and all six affected rows.
The four incident destinations need not have distinct addresses. -/
inductive ReleaseLog (x : Data) (g : Heap) (a : IncidentTable) (d : Finset ℕ) :
    Heap → IncidentTable → Finset ℕ → Prop
  | start : ReleaseLog x g a d g a d
  | add {k tab dead z o} (prev : ReleaseLog x g a d k tab dead)
      (m : z ∈ x.both) (n : z.owner = some o) (new : o.addr ∉ dead) :
      ReleaseLog x g a d (retire k tab z o) (wipe tab o) (insert o.addr dead)

variable {x : Data} {r : ℕ} {h g f k : Heap} {a tab : IncidentTable}
  {dead : Finset ℕ} {s : Mem}

theorem ReleaseLog.keys (log : ReleaseLog x g a ∅ k tab dead) :
    k.keys = g.keys \ dead := by
  induction log with
  | start => simp
  | add prev m n new ih =>
    rw [retire_keys,ih];ext; simp;tauto

theorem ReleaseLog.fresh (log : ReleaseLog x g a ∅ k tab dead)
    (live : LiveGraph x r h g a) : ∀ v ∈ x.all, (tab v).addr ∉ h := by
  induction log with
  | start => exact fun v m => live.placed.fresh _ (List.mem_toFinset.mpr m)
  | add _ _ _ _ ih => exact ih

theorem ReleaseLog.state (log : ReleaseLog x g a ∅ k tab dead)
    (live : LiveGraph x r h g a) : Retiring x k tab dead := by
  induction log with
  | start => exact beginRetire live
  | add prev m n _ ih => exact retire_paths live.graph (prev.fresh live) ih m n

theorem ReleaseLog.untouched (log : ReleaseLog x g a ∅ k tab dead)
    (live : LiveGraph x r h g a) {i : ℕ} (old : i ∈ h) (keep : i ∉ dead)
    (away : ∀ z ∈ x.both, ∀ o ∈ z.owner, o.addr ∈ dead → i ≠ z.addr) :
    k.lookup i = g.lookup i := by
  induction log with
  | start => rfl
  | @add k tab d z o prev m n _ ih =>
    have ne := away z m o n (Finset.mem_insert_self ..)
    obtain ⟨diff,e⟩ := not_or.mp (mt Finset.mem_insert.mpr keep)
    rw [retire,Finmap.lookup_erase_ne diff,updField_lookup_ne _ _ (mt Option.some.inj ne.symm),
      eraseIndex_keep live.graph (prev.fresh live)
        (List.mem_filterMap.mpr ⟨z,m,n⟩ : o ∈ owners x) k i old]
    exact ih e fun q mq p np a => away q mq p np (Finset.mem_insert_of_mem a)

theorem releaseCurrent_runs (live : LiveGraph x r h g a)
    (log : ReleaseLog x g a ∅ k tab dead) (sp : Split s.heap k f)
    {w : Word} (entry : OwnerHeader x w (s.reg 0)) (nil : s.reg 8 = .nil) :
    ∃ t k' tab', (releaseCurrent.toRoutine 8).Runs s t 39 s.size ∧ Split t.heap k' f ∧
      ReleaseLog x g a ∅ k' tab' (dead ∪ addressSet w) := by
  rcases entry with ⟨rfl,absent⟩|⟨z,m,o,n,rfl,cur⟩
  · have ev : releaseCurrent.exec s = some s := by simp [releaseCurrent,Step.exec,absent,nil]
    exact ⟨s,k,tab,(Step.sound _ _ ev).1,sp,by simpa [addressSet] using log⟩
  obtain ⟨t,ev,out⟩ := releaseCurrent_exec live.graph (log.fresh live) (log.state live) sp m n cur nil
  rw [addressSet,Finset.union_singleton]
  split at out
  next mem => exact ⟨t,k,tab,(Step.sound _ _ ev).1,out,by rw [Finset.insert_eq_of_mem mem];exact log⟩
  next fresh => exact ⟨t,_,_,(Step.sound _ _ ev).1,out,.add log m n fresh⟩

end DCH.Unified.Merger.DisjointCoreWindow
