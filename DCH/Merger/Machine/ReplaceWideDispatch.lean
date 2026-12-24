module

public import DCH.Merger.Machine.ReplaceRetainedDispatch
public import DCH.Merger.Machine.RetainedGapPublic

/-! The selected continuation executes on the register and heap state
produced by the coordinate comparison. Transfer its public packet once
after the combined call has reached a real halt. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch
open scoped Classical
set_option maxRecDepth 10000

def separatedReplace (d : Bool) : Routine Width F :=
  .seq 5 testPivot (.branch (.equal 0 2) (liftRoutine (GapCreate.retain d)) (separatedRemove d))

theorem transfer_packet_wide {P Q : Routine Width F} {h w ids vals} (p : Nodes (wideInterface P) h w ids vals) :
    Nodes (wideInterface Q) h w ids vals := by
  induction p with | nil => exact .nil | cons lk rd _ ih => exact .cons lk rd ih

theorem merge_evaluation {P Q U : Routine Width F} {s m : WorkingStore} {time peak}
    (run : P.Runs s m time peak) {c : Comparison Width} {b : Bool} (take_ : c.target m=some b)
    {res : CallResult (wideInterface (if b then Q else U)).machine.State}
    (eval_ : (wideInterface (if b then Q else U)).evaluates ((if b then Q else U).state (if b then Q else U).first m) res) :
    let W := Routine.seq 5 P (.branch c Q U)
    ∃out : CallResult (wideInterface W).machine.State,(wideInterface W).evaluates (W.state W.first s) out ∧ out.output=res.output ∧
      out.state.heap=res.state.heap ∧ out.time≤time+2+res.time ∧ out.peak≤max peak (max m.size res.peak) := by
  let Z := if b then Q else U
  let W := Routine.seq 5 P (.branch c Q U)
  obtain ⟨last,k,⟨ids,pkt,nd,fin⟩,tm,pk⟩ := eval_
  have sub : Z.Runs m (Z.memory last) res.time res.peak := by
    refine ⟨last.pc,k.halted,tm ▸ pk ▸ ?_⟩
    exact Branch.trace_call k
  have linked := Routine.seq_runs 5 run (Routine.branch_runs (P:=Q) (Q:=U) take_ sub)
  obtain ⟨z,store,call_,lt,sp⟩ := linked.call
  have regs : z.reg=last.reg := congrArg Store.reg store
  have heap : z.heap=last.heap := congrArg Store.heap store
  let out : CallResult (wideInterface W).machine.State := ⟨{z with heap:=res.state.heap},res.output,call_.time,call_.space⟩
  refine ⟨out,⟨z,call_,⟨ids,?_,nd,?_⟩,rfl,rfl⟩,rfl,rfl,by change call_.time≤_;omega,sp⟩
  · change Nodes (wideInterface W) z.heap (z.reg 2) ids res.output
    rw [heap,regs]
    exact transfer_packet_wide pkt
  · change ({z with heap:=res.state.heap} : W.machine.State)=_
    rw [fin,heap];rfl

theorem empty_evaluation {P : Routine Width F} {s t : WorkingStore} {work peak}
    (run : P.Runs s t work peak) (nil_ : t.reg 2=.nil) :
    ∃res : CallResult (wideInterface P).machine.State,(wideInterface P).evaluates (P.state P.first s) res ∧ res.output=[] ∧
      res.state.heap=t.heap ∧ res.time≤work ∧ res.peak≤peak := by
  obtain ⟨z,store,k,time,space⟩ := run.call
  have port : z.reg 2=.nil := (congrArg (fun m : WorkingStore => m.reg 2) store).trans nil_
  have heap := congrArg Store.heap store
  exact ⟨⟨z,[],k.time,k.space⟩,⟨z,k,⟨[],by change Nodes (wideInterface P) z.heap (z.reg 2) [] [];rw [port];exact .nil,by simp,rfl⟩,rfl,rfl⟩,rfl,heap,time,space⟩

theorem marshal_wide_wide (P Q : Routine Width F) (s : P.machine.State) (t : Q.machine.State) (same : s.heap=t.heap)
    (reuse : Point→Option ℕ) (L : List Point) :
    let a := (wideInterface P).marshalUsing s reuse L
    let b := (wideInterface Q).marshalUsing t reuse L
    a.state.heap=b.state.heap ∧ a.head=b.head ∧ a.bases=b.bases := by
  let z := reportProgram.state reportProgram.first (smallMemory (P.memory s))
  have x := marshal_banks reportProgram P z s rfl reuse L
  have y := marshal_banks reportProgram Q z t same reuse L
  exact ⟨x.1.symm.trans y.1,x.2.1.symm.trans y.2.1,x.2.2.symm.trans y.2.2⟩

theorem restart_wide (P Q : Routine Width F) (s : P.machine.State) (p : ℕ) (L : List Point) (reuse : Point→Option ℕ)
    (m : WorkingStore) (heap : m.heap=(wideEntry P s p L reuse).heap) (p0 : m.reg 0=.ptr p)
    (p1 : m.reg 1=((wideInterface P).marshalUsing s reuse L).head) :
    let z := Q.state Q.first ⟨m.reg,s.heap⟩
    wideEntry Q z p L reuse=m := by
  let z := Q.state Q.first ⟨m.reg,s.heap⟩
  have same := marshal_wide_wide P Q s z rfl reuse L
  have regs (u : List Point) : ((wideInterface Q).marshalUsing z reuse u).state.reg=z.reg := by
    induction u with | nil => rfl | cons q qs ih => cases h : reuse q <;> simpa only [Program.marshalUsing,h,Program.allocPair] using ih
  apply Store.mk.injEq .. |>.mpr
  refine ⟨?_,same.1.symm.trans heap.symm⟩
  change Function.update (Function.update ((wideInterface Q).marshalUsing z reuse L).state.reg _ (.ptr p)) _ _=m.reg
  rw [regs]
  change Function.update (Function.update m.reg (0 : Fin Width) (.ptr p)) 1 ((wideInterface Q).marshalUsing z reuse L).head=m.reg
  rw [←p0,←same.2.1,←p1,Function.update_eq_self,Function.update_eq_self]

end DCH.Merger.Physical.PaperReplace
