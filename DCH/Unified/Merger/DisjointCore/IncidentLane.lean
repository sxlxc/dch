module
public import DCH.Unified.Merger.DisjointCore.WriteHits
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.IncidentLane
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

def install (h : Heap) (v : Loc) (r : Row) (u : IncidentRec) :=
  (h.insert v.addr (Function.update r 6 (.ptr u.addr))).insert u.addr (incidentRow u)

/-- An allocation log in reverse lane order. The log is proof data only.
The hardware follows the existing predecessor links. -/
inductive Book (base : Heap) : Heap → Word → List (Loc × IncidentRec) → Prop
  | nil : Book base base .nil []
  | cons {h v r u xs} (prev : Book base h (r 3) xs)
      (lk : h.lookup v.addr = some r) (empty : r 6 = .nil) (fresh : u.addr ∉ h) :
      Book base (install h v r u) (.ptr v.addr) ((v,u)::xs)

variable {s : Mem} {h g : Heap} {p : Word} {r : Row} {v : Loc} {u : IncidentRec}
  {xs : List (Loc × IncidentRec)}

def releaseStep : Micro := .seq releaseIncident (.read 0 3 0)
def release := repeatWhileNeq 0 8 8 (releaseStep.toRoutine 8)

theorem restore (lk : h.lookup v.addr = some r) (empty : r 6 = .nil) (fresh : u.addr ∉ h)
    (heap : s.heap = install h v r u) (cur : s.reg 0 = .ptr v.addr) :
    ∃ t, (releaseStep.toRoutine 8).Runs s t 9 s.size ∧
      t.heap = h ∧ t.reg 0 = r 3 ∧ t.reg 8 = s.reg 8 := by
  have ne : v.addr ≠ u.addr := fun e => fresh (e ▸ Finmap.mem_of_lookup_eq_some lk)
  have loc : s.heap.lookup v.addr = some (Function.update r 6 (.ptr u.addr)) := by
    rw [heap,install,Finmap.lookup_insert_of_ne _ ne,Finmap.lookup_insert]
  have live : s.heap.lookup u.addr = some (incidentRow u) := by rw [heap,install,Finmap.lookup_insert]
  obtain ⟨t,run,out,_,head,save⟩ := releaseIncident_runs cur loc rfl live ne.symm
  have restored : t.heap = h := by
    rw [out,heap,install,Function.update_idem,← empty,Function.update_eq_self]
    apply Finmap.ext_lookup
    intro i
    by_cases a : i = v.addr
    · subst i;rw [Finmap.lookup_insert,lk]
    rw [Finmap.lookup_insert_of_ne _ a]
    by_cases b : i = u.addr
    · subst i;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr fresh]
    rw [Finmap.lookup_erase_ne b,Finmap.lookup_insert_of_ne _ b,Finmap.lookup_insert_of_ne _ a]
  have ev : (Step.read 0 3 0).exec t = some (t.put 0 (r 3)) := by
    simp [Step.exec,head,cur,restored,lk]
  exact ⟨_,(Routine.seq_runs 8 run (Step.sound _ _ ev).1).mono le_rfl
    (max_le le_rfl run.output_size),restored,rfl,save⟩

theorem release_runs (a : Book h g p xs) (heap : s.heap = g)
    (head : s.reg 0 = p) (nil : s.reg 8 = .nil) :
    ∃ t, release.Runs s t (11*xs.length+1) s.size ∧ t.heap = h := by
  induction a generalizing s with
  | nil => exact ⟨_,whileNeq_done (head.trans nil.symm),heap⟩
  | cons prev lk vacant fresh ih =>
    obtain ⟨y,go,hp,cur,keep⟩ := restore lk vacant fresh heap head
    obtain ⟨t,run,out⟩ := ih hp cur (keep.trans nil)
    have sz := go.output_size
    exact ⟨_,(whileNeq_step (by simp [head,nil]) go run).mono
      (by simp only [List.length_cons];omega) (by omega),out⟩

end DCH.Unified.Merger.DisjointCore.IncidentLane
