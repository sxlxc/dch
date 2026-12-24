module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactLog
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open CertRefine GuardWindowBridge Schedule MergerBands
variable {events : List Event} {search : Update.Query}

theorem event_fields (s : State) (east : Bool) (q : Exact.Query) (search : Update.Query) :
    let e := event s east q search
    e.row 0 = .ptr (firstNode east q).node ∧ e.row 1 = .ptr (lastNode east q).node ∧
    e.row 2 = .ptr (sepAddr s) ∧
    e.row 8 = .ptr (firstNode east q).node ∧ e.row 9 = .ptr (lastNode east q).node ∧
    ∀ i : Fin 10, 3 ≤ i.val → i.val < 8 → e.row i = saved s (Emit.source i) := by
  obtain ⟨a,b,c,f8,f9,keep⟩ := staged.fields s east q
  refine ⟨a,b,c,f8,f9,?_⟩
  intro i hi hlt
  have ne (j : Fin 10) (m : j.val ≠ i.val) : Emit.source i ≠ Emit.source j := by
    intro eq
    have := congrArg Fin.val eq
    change 10+i.val = 10+j.val at this
    omega
  exact keep _ (ne _ (by omega)) (ne _ (by omega)) (ne _ (by omega)) (ne _ (by omega)) (ne _ (by omega))

def record : Machine := .seq (port 27) (Emit.stage.toRoutine (port 27))
  (.seq (port 27) Emit.routine (rCopy (port 3) (slot (Emit.source 3))))

def issue (east : Bool) : Machine :=
  .seq (port 27) ((stage east).toRoutine (port 27)) record

theorem record_runs (search : Update.Query) (log : Log s.heap events)
    (head : saved s (Emit.source 3) = headE events)
    (fresh : ∀ a ∈ events, (Emit.ticket s search).row 2 ≠ a.row 2) :
    let e := Emit.ticket s search
    ∃ t, record.Runs s t 51 (s.size+1) ∧ saved t = Function.update (saved s) (Emit.source 3)
      (.ptr e.slot) ∧ t.heap = s.heap.insert e.slot e.row := by
  intro e
  obtain ⟨a,one,bank,hp,eq,pos,_⟩ := Emit.stage_runs s search
  obtain ⟨b,two,ptr,out⟩ := Emit.code_runs (s:=low a) search (pos.trans head)
    (fun _ m => hp.symm ▸ log.live _ m)
  rw [eq] at ptr out
  have changed : Emit.cons e events = e::events ∧
      Emit.extend (low a).heap e events = (low a).heap.insert e.slot e.row := by
    cases events with
    | nil => exact ⟨rfl,rfl⟩
    | cons v vs =>
      have ne : e.row 2 ≠ v.row 2 := fresh _ List.mem_cons_self
      simp [Emit.cons,Emit.extend,ne]
  rw [changed.1] at ptr
  rw [changed.2] at out
  obtain ⟨v,run,lo,keep⟩ := embed_runs (s:=a) two
  have hp' : v.heap = s.heap.insert e.slot e.row := by
    change (low v).heap = _
    rw [lo,out];change a.heap.insert _ _ = _;rw [hp]
  have hd : v.reg (port 3) = .ptr e.slot := by
    change (low v).reg 3 = _
    rw [lo];exact ptr
  have cp := rCopy_runs v (port 3) (slot (Emit.source 3))
  rw [hd] at cp
  refine ⟨_,(Routine.seq_runs _ one (Routine.seq_runs _ run cp)).mono le_rfl
    (by have := one.output_size;have fin : v.size ≤ a.size+1 := run.output_size
        change max s.size (max (a.size+1) v.size) ≤ s.size+1;omega),?_,hp'⟩
  rw [←bank,←keep]
  funext i
  by_cases eq : i = Emit.source 3
  · subst i;simp [Fusion.reg_saved,Store.put]
  have ne : slot i ≠ slot (Emit.source 3) :=
    fun h => eq (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
  simp only [Fusion.reg_saved,Store.put,Function.update_of_ne eq,Function.update_of_ne ne]

end DCH.Unified.Merger.TwoPhaseEngine.Contact
