module

public import DCH.Machine.StableFields
public import DCH.Machine.ArenaOrdinary
import Mathlib.Tactic

/-! A growing phase may allocate while preserving all caller metadata.
A subsequent shrinking phase may release temporary cells. Neither changes
any appended field at an address that was live at entry and survives. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.RecordFields
open FingerTree.Code.Flow
open scoped Classical

def Supported (e : Extra K) (h : HeapFrame.Rows F) := ∀i,i∉h.keys → e i=fun _ => .nil

private theorem grow_step {M : PointerMachine} {s t : M.State} (safe : Allowed true (M.code s.pc))
    (walk : M.step s=some t) (e : Extra K) (ready : Supported e s.heap) :
    stepExtra s e=e ∧ Supported e t.heap := by
  by_cases alloc : ∃ r n,M.code s.pc=.alloc r n
  · obtain ⟨r,n,op⟩ := alloc
    have same : e s.fresh=fun _ => .nil := ready _ (fresh_not_mem s)
    constructor
    · simp [stepExtra,op,cleared,←same,Function.update_eq_self]
    · simp [PointerMachine.step,op] at walk
      subst t
      intro i miss
      apply ready i
      intro hi
      exact miss (Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp hi))))
  · have plain : Arena.Plain (M.code s.pc) := by
      cases op : M.code s.pc <;> simp_all [Arena.Plain,Allowed]
    have eq := Arena.ordinary_keys walk plain
    constructor
    · cases op : M.code s.pc <;> simp_all [stepExtra,Arena.Plain]
    · intro i hi;rw [eq] at hi;exact ready i hi

theorem Growing.runs {P : Routine R F} (safe : Growing P) (e : Extra K) {s t : Store R F} {k p}
    (ready : Supported e s.heap) (run : P.Runs s t k p) : (routine P K).Runs (store e s) (store e t) k p := by
  have lift {a b : P.machine.State} {n c} (path : Trace P.machine a b n c) (supp : Supported e a.heap) :
      Trace (machine P.machine K) (state e a) (state e b) n c := by
    induction path with
    | refl a => exact (Trace.refl (state e a)).weaken le_rfl (by change (heap e a.heap).keys.card≤_;rw [keys])
    | @step a b u n c taken _ ih =>
      obtain ⟨eq,more⟩ := grow_step (safe a.pc) taken e supp
      have ev := step e taken
      rw [eq] at ev
      exact (Trace.step ev (ih more)).weaken le_rfl (by change max (heap e a.heap).keys.card c≤_;rw [keys])
    | weaken _ ht hp ih => exact (ih supp).weaken ht hp
  obtain ⟨j,halt,path⟩ := run
  exact ⟨j,by simp [routine,halt,fields],lift path ready⟩

structure Phases (P Q : Routine R F) (s t : Store R F) (k p : ℕ) : Prop where
  parts : ∃ m a b x y,P.Runs s m a x ∧ Q.Runs m t b y ∧ a+1+b≤k ∧ max x y≤p

theorem phases_seq {P Q : Routine R F} {s m t k a p b} (first : P.Runs s m k p) (last : Q.Runs m t a b) :
    Phases P Q s t (k+1+a) (max p b) := ⟨m,k,a,p,b,first,last,le_rfl,le_rfl⟩

theorem Phases.mono {P Q : Routine R F} {s t k p k' p'} (h : Phases P Q s t k p) (ht : k≤k') (hp : p≤p') :
    Phases P Q s t k' p' := by
  obtain ⟨m,a,b,x,y,first,last,time,peak⟩ := h.parts
  exact ⟨m,a,b,x,y,first,last,time.trans ht,peak.trans hp⟩

theorem Phases.runs {P Q : Routine R F} {s t k p} (h : Phases P Q s t k p) (r : Fin R) : (Routine.seq r P Q).Runs s t k p := by
  obtain ⟨m,a,b,x,y,first,last,time,peak⟩ := h.parts
  exact (Routine.seq_runs r first last).mono time peak

theorem Phases.widen {P Q : Routine R F} {s t k p} (h : Phases P Q s t k p) (r : Fin R)
    (e : Extra K) (ready : Supported e s.heap) (first : Growing P) (last : Stable Q) :
    (Routine.seq r (routine P K) (routine Q K)).Runs (store e s) (store e t) k p := by
  obtain ⟨m,a,b,x,y,grow,shrink,time,peak⟩ := h.parts
  exact (Routine.seq_runs r (first.runs e ready grow) (last.runs e shrink)).mono time peak

end DCH.PointerMachine.RecordFields
