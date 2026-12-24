module
public import DCH.Unified.Merger.DisjointCoreFront.RayPush
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open TieBookWrapper (Mem Code Split)
open FingerTree24Mut (Step)

namespace Ray

def loop : Code := repeatWhileNeq 0 1 8 (push.toRoutine 8)
def build : Code := .seq 8 (InitLane.clear.toRoutine 8) loop

variable {f : Heap} {cs : List ℕ} {s : Mem}

theorem of_prepared {vs : List Loc} (rep : Prepared f vs) :
    Input f .nil (InitLane.first vs) (vs.map Loc.cache) := by
  induction vs with
  | nil => exact .done
  | cons v vs ih =>
    obtain ⟨_,⟨r,lk,n,p⟩,more⟩ := rep
    exact .cons (by simp) lk p (by rw [n];exact ih more)

private theorem loop_runs {w stop : Word} (input : Input f stop w cs)
    {acc : List ℕ} (st : Building f acc s) (cur : s.reg 0 = w) (end_ : s.reg 1 = stop) :
    ∃ t, loop.Runs s t (16*cs.length+1) (s.size+cs.length) ∧
      Building f (cs.reverse ++ acc) t ∧ t.reg 0 = stop := by
  induction input generalizing s acc with
  | done => exact ⟨s,whileNeq_done (cur.trans end_.symm),st,cur⟩
  | cons more lk pay _ ih =>
    obtain ⟨g,part,old⟩ := st.rows
    obtain ⟨u,go,state,next,save⟩ := push_runs part old rfl rfl st.zero cur lk pay
    obtain ⟨t,run,done_,last⟩ := ih state next (save.trans end_)
    have sz := go.output_size
    have ne : s.reg 0 ≠ s.reg 1 := by rw [cur,end_];exact more
    exact ⟨t,(whileNeq_step ne go run).mono (by simp;omega) (by simp;omega),
      by simpa using done_,last⟩

theorem build_runs (input : Input s.heap (s.reg 1) (s.reg 0) cs) :
    ∃ t g, build.Runs s t (16*cs.length+7) (s.size+cs.length) ∧
      Split t.heap g s.heap ∧ RowsAt g (t.reg 3) (t.reg 2) .nil cs.reverse ∧
      g.keys.card = cs.length := by
  let u := ((s.put 2 .nil).put 3 .nil).put 8 .nil
  have st : Building s.heap [] u :=
    ⟨⟨∅,⟨Finmap.empty_union.symm,TieBookWrapper.emptySep _⟩,.nil _⟩,rfl⟩
  have start : (InitLane.clear.toRoutine 8).Runs s u 5 s.size := (Step.sound _ _ rfl).1
  obtain ⟨t,run,⟨⟨g,part,rows⟩,_⟩,_⟩ := loop_runs input st rfl rfl
  rw [List.append_nil] at rows
  have sz : u.size = s.size := rfl
  exact ⟨t,g,(Routine.seq_runs 8 start run).mono (by omega) (by omega),part,rows,
    by simpa using rows.size⟩

end Ray

open Ray

def materializeRays : Routine R_front 10 := (build.bank 19).bank spare
def releaseRays : Routine R_front 10 :=
  (Routine.seq 8 (rCopy 2 0) (destructor.code.bank 2)).bank spare

variable {s : Store R_front 10} {g f : Heap} {cs : List ℕ}

theorem materializeRays_runs (input : Input s.heap ((wide s).reg 1) ((wide s).reg 0) cs) :
    ∃ t g, materializeRays.Runs s t (16*cs.length+7) (s.size+cs.length) ∧
      Split t.heap g s.heap ∧ RowsAt g ((wide t).reg 3) ((wide t).reg 2) .nil cs.reverse ∧
      g.keys.card = cs.length := by
  obtain ⟨t,a,go,part,rows,size⟩ := build_runs (s:=small s) input
  let e := (wide s).extra (R:=16) (K:=19)
  let ext := s.extra (R:=35) (K:=spare)
  have one := build.bank_runs e go
  have eq : (small s).extend e = wide s := Store.extend_base _
  rw [eq] at one
  have two := (build.bank 19).bank_runs ext one
  have top : (wide s).extend ext = s := Store.extend_base _
  rw [top] at two
  refine ⟨_,a,two,part,?_,size⟩
  have back : wide ((t.extend e).extend ext) = t.extend e := Store.base_extend ..
  rw [back]
  change RowsAt a ((t.extend e).reg (Fin.castAdd 19 (3 : Fin 16)))
    ((t.extend e).reg (Fin.castAdd 19 (2 : Fin 16))) _ _
  simp only [Store.extend,Fin.addCases_left]
  exact rows

theorem releaseRays_runs (part : Split s.heap g f)
    (rows : RowsAt g ((wide s).reg 3) ((wide s).reg 2) .nil cs) :
    ∃ t, releaseRays.Runs s t (10*(1+cs.length)+2) s.size ∧ t.heap = f := by
  let u := (wide s).put 0 ((wide s).reg 2)
  obtain ⟨t,run,out⟩ := destructor.sound (u.base (R:=33) (K:=2)) rows.owns part.eq part.sep
  have one := destructor.code.bank_runs (u.extra (R:=33) (K:=2)) run
  rw [Store.extend_base] at one
  have go := Routine.seq_runs 8 (rCopy_runs (wide s) 2 0) one
  have call := (Routine.seq 8 (rCopy 2 0) (destructor.code.bank 2)).bank_runs
    (s.extra (R:=35) (K:=spare)) go
  have eq : (wide s).extend (s.extra (R:=35) (K:=spare)) = s := Store.extend_base _
  rw [eq] at call
  refine ⟨_,call.mono ?_ (max_le le_rfl le_rfl),out⟩
  rw [rows.size,show destructor.rate = 10 from rfl]
  omega

end DCH.Unified.Merger.DisjointCoreFront
