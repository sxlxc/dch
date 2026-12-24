module

public import DCH.Merger.Machine.ReplaceLinkedCall
public import DCH.Merger.Machine.ReplaceGapSearch

/-! The composed FindBridge machine uses two nested banks for protecting
the caller. Lift the public packet and report evaluations to that fixed
machine, preserving every work and peak-space charge. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice BridgeCode BridgeCode.RepairBatch

abbrev WorkingStore := Store Width F
def liftRoutine (P : Routine R F) : Routine Width F := (P.bank R).bank (R+R)
def wideInterface (P : Routine Width F) : Program :=
  ⟨P.machine,P.first,P.first,P.first,⟨fun i => ⟨i.val,by change i.val<768;omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val (n:=768)) h)⟩,
    ⟨fun i => ⟨i.val,by change i.val<9;omega⟩,fun _ _ h => Fin.ext (congrArg (Fin.val (n:=9)) h)⟩⟩

theorem lift_routine {P : Routine R F} {s t : Mem} {work peak} (run : P.Runs s t work peak)
    (inner : Reg→Word) (outer : Fin (R+R)→Word) :
    (liftRoutine P).Runs ((s.extend inner).extend outer) ((t.extend inner).extend outer) work peak :=
  (P.bank R).bank_runs outer (P.bank_runs inner run)

theorem transfer_wide {P : Routine R F} {W : Routine Width F} {h : Storage} {w ids vals}
    (v : Nodes (interface P) h w ids vals) : Nodes (wideInterface W) h w ids vals := by
  induction v with | nil => exact .nil | cons lk ptr _ ih => exact .cons lk ptr ih

theorem wide_return {P : Routine Width F} {Q : Routine R F} {s : WorkingStore} {t : Mem} {hi tmp work peak}
    (run : P.Runs s ((t.extend hi).extend tmp) work peak) {res : CallResult (interface Q).machine.State}
    (ev : (interface Q).evaluates (Q.state Q.first t) res) :
    let W := Routine.seq (5 : Fin Width) P (liftRoutine Q)
    ∃out : CallResult (wideInterface W).machine.State,
      (wideInterface W).evaluates (W.state W.first s) out ∧ out.output=res.output ∧ out.state.heap=res.state.heap ∧
        out.time≤work+1+res.time ∧ out.peak≤max peak res.peak := by
  obtain ⟨last,c,⟨ids,packet,nd,state⟩,time,space⟩ := ev
  have rr : Q.Runs t (Q.memory last) res.time res.peak := ⟨last.pc,c.halted,time ▸ space ▸ Branch.trace_call c⟩
  let W := Routine.seq (5 : Fin Width) P (liftRoutine Q)
  obtain ⟨z,store,call_,tm,pk⟩ := (Routine.seq_runs (5 : Fin Width) run (lift_routine rr hi tmp)).call
  have port : z.reg 2=last.reg (2 : Reg) := congrArg (fun k : WorkingStore => k.reg 2) store
  have heap : z.heap=last.heap := congrArg Store.heap store
  let out : CallResult (wideInterface W).machine.State := ⟨{z with heap:=res.state.heap},res.output,call_.time,call_.space⟩
  refine ⟨out,⟨z,call_,⟨ids,?_,nd,?_⟩,rfl,rfl⟩,rfl,rfl,tm,pk⟩
  · change Nodes (wideInterface W) z.heap (z.reg 2) ids res.output
    rw [heap,port];exact transfer_wide packet
  · change ({z with heap:=res.state.heap} : W.machine.State)=_
    rw [heap,state];rfl

def smallMemory (m : WorkingStore) : Mem := (m.base (K:=R+R)).base (K:=R)

theorem marshal_banks (P : Routine R F) (W : Routine Width F) (s : P.machine.State) (t : W.machine.State)
    (h : s.heap=t.heap) (reuse : Point→Option ℕ) (L : List Point) :
    let a := (interface P).marshalUsing s reuse L
    let b := (wideInterface W).marshalUsing t reuse L
    a.state.heap=b.state.heap ∧ a.head=b.head ∧ a.bases=b.bases := by
  induction L with
  | nil => exact ⟨h,rfl,rfl⟩
  | cons q qs ih =>
    obtain ⟨heap,hd,bs⟩ := ih
    cases v : reuse q <;> simp only [Program.marshalUsing,v,Program.allocPair,PointerMachine.State.fresh,heap,hd,bs] <;>
      constructor <;> first | rfl | (constructor <;> first | rfl | trivial)

def wideEntry (W : Routine Width F) (t : W.machine.State) (addr : ℕ) (L : List Point) (reuse : Point→Option ℕ) : WorkingStore :=
  let a := (wideInterface W).marshalUsing t reuse L
  W.memory ((wideInterface W).start a.state W.first (.ptr addr) a.head)

private theorem marshalled_regs (N : Program) (z : N.machine.State) (reuse : Point→Option ℕ) (L : List Point) : (N.marshalUsing z reuse L).state.reg=z.reg := by
    induction L with
    | nil => rfl
    | cons p ps ih =>
      cases h : reuse p <;> simpa only [Program.marshalUsing,h,Program.allocPair] using ih

private def regBank (i : Reg) : Fin Width := Fin.castAdd (R+R) (Fin.castAdd R i)

private theorem arguments (g : Fin Width→Word) (x y : Word) (i : Reg) :
    Function.update (Function.update (fun j : Reg => g (regBank j)) 0 x) 1 y i=
      Function.update (Function.update g (regBank 0) x) (regBank 1) y (regBank i) := by
  have inj : Function.Injective regBank := fun _ _ eq => Fin.castAdd_inj.mp (Fin.castAdd_inj.mp eq)
  simp only [Function.update_apply,inj.eq_iff]

theorem small_entry (P : Routine R F) (W : Routine Width F) (t : W.machine.State) (addr : ℕ) (L : List Point) (reuse : Point→Option ℕ) :
    let s := P.state P.first (smallMemory (W.memory t))
    entryStore P s addr L reuse=smallMemory (wideEntry W t addr L reuse) := by
  let s := P.state P.first (smallMemory (W.memory t))
  have ⟨a,b,_⟩ := marshal_banks P W s t rfl reuse L
  apply Store.mk.injEq .. |>.mpr
  constructor
  · funext k
    change (Function.update (Function.update ((interface P).marshalUsing s reuse L).state.reg _ (.ptr addr)) _ _ k)=
      (Function.update (Function.update ((wideInterface W).marshalUsing t reuse L).state.reg _ (.ptr addr)) _ _ (Fin.castAdd (R+R) (Fin.castAdd R k)))
    rw [marshalled_regs (interface P) s reuse L,marshalled_regs (wideInterface W) t reuse L,show ((interface P).marshalUsing (P.state P.first (smallMemory (W.memory t))) reuse L).head=_ from b]
    exact arguments t.reg _ _ k
  · exact a

theorem wide_start_eval (W : Routine Width F) (s : W.machine.State) (addr : ℕ) (L : List Point) (reuse : Point→Option ℕ)
    {out : CallResult (wideInterface W).machine.State} (ev : (wideInterface W).evaluates (W.state W.first (wideEntry W s addr L reuse)) out) :
    let a := (wideInterface W).marshalUsing s reuse L
    (wideInterface W).evaluates ((wideInterface W).start a.state W.first (.ptr addr) a.head) out := ev

end DCH.Merger.Physical.PaperReplace
