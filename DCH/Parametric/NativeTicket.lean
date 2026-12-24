module

public import DCH.Merger.Machine.WideMerger
public import DCH.Merger.Machine.BridgeScript
public import DCH.Merger.Machine.PhaseCode
public import DCH.Parametric.Ticket
import Mathlib.Tactic

/-! Read an original line ticket from a real appended base-record field.
The routine returns both scalar coordinates and the original input
address without searching a dictionary. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Ticket.Native
open PointerMachine RecordFields Merger Merger.Physical.BridgeCode
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (P : Program)

def code : Script 5 (P.machine.fields+1) := ops
  [.read 0 (Fin.castAdd 1 (P.field 0)) 1,.read 1 (Fin.castAdd 1 (P.field 0)) 2,
   .read 1 (Fin.castAdd 1 (P.field 1)) 3,.read 1 (Fin.natAdd P.machine.fields 0) 4]

def field (tags : Fields) : Extra 1 := fun a _ => ((tags a).map Word.ptr).getD .nil

theorem read {s : P.machine.State} {loc addr ticket : ℕ} {p : Point} (ref : P.baseOf s loc=some addr)
    (pt : P.pointAt s addr=some p) (more : Extra 1) (name : more addr 0=.ptr ticket)
    (regs : Fin 5→Word) (arg : regs 0=.ptr loc) :
    let start : Store 5 (P.machine.fields+1) := ⟨regs,heap more s.heap⟩
    ∃ target,((code P).code 0).Runs start target 8 start.size ∧ target.heap=start.heap ∧
      target.reg 2=.scalar p.1 ∧ target.reg 3=.scalar p.2 ∧ target.reg 4=.ptr ticket := by
  cases hl : s.heap.lookup loc with
  | none => simp [Program.baseOf,hl] at ref
  | some lr =>
    cases el : lr (P.field 0) <;> simp [Program.baseOf,hl,el] at ref
    subst addr
    rename_i addr
    cases hb : s.heap.lookup addr with
    | none => simp [Program.pointAt,hb] at pt
    | some br =>
      cases vx : br (P.field 0) <;> cases vy : br (P.field 1) <;> simp [Program.pointAt,hb,vx,vy] at pt
      rename_i x y
      subst p
      let a : Store 5 (P.machine.fields+1) := ⟨regs,heap more s.heap⟩
      let u := (((a.put 1 (.ptr addr)).put 2 (.scalar x)).put 3 (.scalar y)).put 4 (.ptr ticket)
      have exec : (code P).exec a=some u := by
        simp [code,ops,Script.exec,Atom.exec,a,u,Store.put,Function.update,arg,hl,hb,el,vx,vy,name]
      exact ⟨u,((code P).sound 0 exec).1,rfl,by simp [u,Store.put,Function.update],by simp [u,Store.put,Function.update],by simp [u,Store.put]⟩

/-- For this concrete creation program all calls are allocation-only.
Every pre-marshalled ticket survives the complete native creation path. -/
theorem create_fields {s : Merger.Physical.SharedHandle.Creation.program.machine.State}
    {r : CallResult Merger.Physical.SharedHandle.Creation.program.machine.State}
    (ev : Merger.Physical.SharedHandle.Creation.program.evaluates s r) (e : Extra K) :
    ∃ next,(Wide.program Merger.Physical.SharedHandle.Creation.program K).evaluates (state e s)
      (Wide.result Merger.Physical.SharedHandle.Creation.program next r) ∧ ∀a∈s.heap.keys,next a=e a := by
  obtain ⟨next,eval_,t,call,_,protect⟩ := Wide.evaluates _ ev e
  exact ⟨next,eval_,fun a ha => protect _ (fun y hy => (AllocationPhase.throughout call.exec Merger.Physical.PhaseCode.creation y hy).1 ha)⟩

end DCH.Parametric.Ticket.Native
