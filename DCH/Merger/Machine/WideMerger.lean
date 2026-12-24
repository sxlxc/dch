module

public import DCH.Machine.RecordCall
public import DCH.Merger.Program
import Mathlib.Tactic

/-! Compile a merger to records with additional caller-owned fields.
The actual output spine has the same node and locator addresses, and
surviving allocations preserve every appended caller field. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Wide
open PointerMachine RecordFields
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (P : Program)

def program (P : Program) (K : ℕ) : Program :=
  ⟨machine P.machine K,P.createLabel,P.replaceLeft,P.replaceRight,P.port,
    P.field.trans ⟨Fin.castAdd K,Fin.castAdd_injective ..⟩⟩

theorem nodes {h : Heap P} {w : Word} {ns ids : List ℕ} (n : Nodes P h w ns ids) (e : Extra K) :
    Nodes (program P K) (heap e h) w ns ids := by
  induction n with
  | nil => exact .nil
  | @cons a b r ns ids lk head rest ih =>
    have inc : (heap e h).lookup a=some (extend r (e a)) := by simp [lk]
    exact .cons inc ((first r (e a) (P.field 0)).trans head) ((first r (e a) (P.field 1)) ▸ ih)

theorem releaseList (e : Extra K) (ns : List ℕ) (h : Heap P) :
    ns.foldl (fun k a => k.erase a) (heap e h)=heap e (ns.foldl (fun k a => k.erase a) h) := by
  induction ns generalizing h with
  | nil => rfl
  | cons a ns ih =>simp only [List.foldl_cons,←RecordFields.erase,ih]

def result (e : Extra K) (r : CallResult P.machine.State) : CallResult (program P K).machine.State :=
  ⟨state e r.state,r.output,r.time,r.peak⟩

theorem finishes {s : P.machine.State} {r : CallResult P.machine.State} (done_ : P.finishes s r) (e : Extra K) :
    (program P K).finishes (state e s) (result P e r) := by
  obtain ⟨ns,nspec,nd,post⟩ := done_
  refine ⟨ns,nodes P nspec e,nd,?_⟩
  dsimp only [result,state];rw [post]
  exact congrArg (fun h => (⟨s.pc,s.reg,h⟩ : (program P K).machine.State)) (releaseList P e ns s.heap).symm

theorem evaluates {s : P.machine.State} {r : CallResult P.machine.State} (run : P.evaluates s r) (e : Extra K) :
    ∃ next,(program P K).evaluates (state e s) (result P next r) ∧
      ∃ end_, ∃ call : P.machine.Call s end_,P.finishes end_ r ∧
        ∀i,(∀a∈call.states,i∈a.heap.keys) → next i=e i := by
  obtain ⟨end_,clock,ok,time,space⟩ := run
  let next := finish e clock.states
  exact ⟨next,⟨_,RecordFields.call e clock,finishes P ok next,time.trans (call_time ..).symm,space.trans (call_space ..).symm⟩,
    end_,clock,ok,fun _ present => finish_live e present⟩

theorem stored {s : P.machine.State} {a : ℕ} {p : Point} (found : P.pointAt s a=some p) (e : Extra K) :
    (program P K).pointAt (state e s) a=some p := by
  cases lk : s.heap.lookup a with
  | none => simp [Program.pointAt,lk] at found
  | some r =>
    cases x : r (P.field 0) <;> cases y : r (P.field 1) <;> simp [Program.pointAt,lk,x,y] at found
    simpa [Program.pointAt,program,state,lk,x,y] using found

theorem base {s : P.machine.State} {a b : ℕ} (found : P.baseOf s a=some b) (e : Extra K) :
    (program P K).baseOf (state e s) a=some b := by
  cases lk : s.heap.lookup a with
  | none => simp [Program.baseOf,lk] at found
  | some r =>
    cases x : r (P.field 0) <;> simp [Program.baseOf,lk,x] at found
    subst b;simp [Program.baseOf,program,state,lk,x]

end DCH.Merger.Wide
