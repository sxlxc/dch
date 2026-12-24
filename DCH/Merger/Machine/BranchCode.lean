module

public import DCH.Merger.Machine.Deterministic
public import DCH.Merger.Machine.Packets
import Mathlib.Tactic

/-! Fixed-code assembly for public operations with several terminating
branches. Relocation preserves every arithmetic instruction, pointer
access and allocation, including calls already proved at another label. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.Branch
open PointerMachine FingerTree.Code FingerTree.Code.Flow Link

def eitherCode {A B} (a : Bytecode A) (b : Bytecode B) : Bytecode (A+B) :=
  Fin.addCases (fun i => rename (left B) (a i)) (fun i => rename (right A) (b i))

@[simp] theorem either_left {A B} (a : Bytecode A) (b : Bytecode B) (i : Fin A) :
    eitherCode a b (left B i)=rename (left B) (a i) := by simp [eitherCode,left]

@[simp] theorem either_right {A B} (a : Bytecode A) (b : Bytecode B) (i : Fin B) :
    eitherCode a b (right A i)=rename (right A) (b i) := by simp [eitherCode,right]

def switchCode {A B} (a : Bytecode A) (b : Bytecode B) (target : Fin A → Fin B) : Bytecode (A+B) :=
  Fin.addCases (fun i => match a i with
    | .halt => .equal 0 0 (right A (target i)) (right A (target i))
    | op => rename (left B) op) (fun i => rename (right A) (b i))

@[simp] theorem switch_left {A B} (a : Bytecode A) (b : Bytecode B) (target : Fin A → Fin B) (i : Fin A) :
    switchCode a b target (left B i)=match a i with
    | .halt => .equal 0 0 (right A (target i)) (right A (target i))
    | op => rename (left B) op := by simp [switchCode,left]

@[simp] theorem switch_right {A B} (a : Bytecode A) (b : Bytecode B) (target : Fin A → Fin B) (i : Fin B) :
    switchCode a b target (right A i)=rename (right A) (b i) := by simp [switchCode,right]

theorem head {A B} {a : Bytecode A} (b : Bytecode B) (target : Fin A → Fin B) {s t : (withCode a).State} {k p}
    (run : Trace (withCode a) s t k p) (stop : a t.pc=.halt) :
    Trace (withCode (switchCode a b target)) (liftState _ (left B) s) ⟨right A (target t.pc),t.reg,t.heap⟩
      (k+1) (max p t.heap.keys.card) := by
  have prefix_ := lift_trace (switchCode a b target) (left B) (a:=a) (by
    intro i act; rw [switch_left]; cases e : a i <;> simp_all) run
  have jump : (withCode (switchCode a b target)).step (liftState _ (left B) t)=some ⟨right A (target t.pc),t.reg,t.heap⟩ := by
    simp [PointerMachine.step,withCode,liftState,stop]
  have transfer : Trace (withCode (switchCode a b target)) (liftState _ (left B) t) ⟨right A (target t.pc),t.reg,t.heap⟩
      1 t.heap.keys.card := by simpa [liftState] using Trace.step jump (Trace.refl _)
  exact prefix_.then_ transfer

private theorem fold_peak {M : PointerMachine} (xs : List M.State) (n : ℕ) :
    xs.foldl (fun a s => max a s.heap.keys.card) n = max n (xs.foldl (fun a s => max a s.heap.keys.card) 0) := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons,zero_max]
    rw [ih (max n a.heap.keys.card),ih a.heap.keys.card,max_assoc]

theorem trace_call {M : PointerMachine} {s t : M.State} (c : M.Call s t) : Trace M s t c.time c.space := by
  suffices ∀ {i j : M.State} {ops ms}, M.transitions.Execution i ops j ms →
      Trace M i j ops.length (ms.foldl (fun a s => max a s.heap.keys.card) 0) from this c.exec
  intro i j ops ms e
  induction e with
  | refl a => simpa using Trace.refl a
  | @stepL a b z _ ops ms tr _ ih =>
    simpa [fold_peak ms a.heap.keys.card] using Trace.step tr.2 ih

def native {N : ℕ} (code : Bytecode N) (c l r : Fin N) : Program :=
  {(standard code c) with replaceLeft:=l,replaceRight:=r}

theorem nodes {A B} {a : Bytecode A} {b : Bytecode B} {ca la ra cb lb rb h w ids xs}
    (s : Nodes (native a ca la ra) h w ids xs) : Nodes (native b cb lb rb) h w ids xs := by
  induction s with
  | nil => exact .nil
  | cons lk v _ ih => exact .cons lk v ih

/-- Relocation consumes the same list at the output port. -/
theorem transport {A B} {a : Bytecode A} {b : Bytecode B} {ca la ra cb lb rb} (embed : Fin A → Fin B)
    (code : ∀ i, b (embed i)=rename embed (a i)) {s : (withCode a).State} {r : CallResult (withCode a).State}
    (eval_ : (native a ca la ra).evaluates s r) :
    ∃ v : CallResult (withCode b).State, (native b cb lb rb).evaluates (liftState b embed s) v ∧
      v.output=r.output ∧ v.state.reg=r.state.reg ∧ v.state.heap=r.state.heap ∧ v.time≤r.time ∧ v.peak≤r.peak := by
  obtain ⟨t,c,⟨ids,out_,nd,fin⟩,time,peak⟩ := eval_
  have path := lift_trace b embed (fun i _ => code i) (trace_call c)
  have halt_ : (withCode b).code (liftState b embed t).pc=.halt := by
    exact (code t.pc).trans (congrArg (rename embed) (show a t.pc=.halt from c.halted))
  obtain ⟨cc,lt,sp⟩ := path.call halt_
  let v : CallResult (withCode b).State := ⟨liftState b embed r.state,r.output,cc.time,cc.space⟩
  refine ⟨v,⟨liftState b embed t,cc,⟨ids,nodes (a:=a) (ca:=ca) (la:=la) (ra:=ra) (b:=b) (cb:=cb) (lb:=lb) (rb:=rb) out_,nd,?_⟩,rfl,rfl⟩,rfl,rfl,rfl,time ▸ lt,peak ▸ sp⟩
  change liftState b embed r.state=_
  rw [fin]; rfl

/-- Continue through an embedded complete call after a verified prefix. -/
theorem continueCall {A B} {a : Bytecode A} {b : Bytecode B} {ca la ra cb lb rb}
    (embed : Fin A → Fin B) (code : ∀ i, b (embed i)=rename embed (a i))
    {s : (withCode b).State} {t : (withCode a).State} {r : CallResult (withCode a).State} {k p}
    (prefix_ : Trace (withCode b) s (liftState b embed t) k p)
    (eval_ : (native a ca la ra).evaluates t r) :
    ∃ v : CallResult (withCode b).State, (native b cb lb rb).evaluates s v ∧
      v.output=r.output ∧ v.state.reg=r.state.reg ∧ v.state.heap=r.state.heap ∧
      v.time≤k+r.time ∧ v.peak≤max p r.peak := by
  obtain ⟨end_,c,⟨ids,out_,nd,fin⟩,time,peak⟩ := eval_
  have tail := lift_trace b embed (fun i _ => code i) (trace_call c)
  have stop : (withCode b).code (liftState b embed end_).pc=.halt :=
    (code end_.pc).trans (congrArg (rename embed) (show a end_.pc=.halt from c.halted))
  obtain ⟨cc,ht,hp⟩ := (prefix_.then_ tail).call stop
  let v : CallResult (withCode b).State := ⟨liftState b embed r.state,r.output,cc.time,cc.space⟩
  refine ⟨v,⟨liftState b embed end_,cc,⟨ids,nodes (a:=a) (ca:=ca) (la:=la) (ra:=ra) (b:=b) (cb:=cb) (lb:=lb) (rb:=rb) out_,nd,?_⟩,rfl,rfl⟩,
    rfl,rfl,rfl,time ▸ ht,peak ▸ hp⟩
  change liftState b embed r.state=_
  rw [fin]; rfl

end DCH.Merger.Physical.Branch
