module

public import DCH.Merger.Machine.BridgeMark

/-! Native linear initialization of every incoming bridge field on a
newly published list of stable handles. It reads the real ownership and
successor links, and writes one field per visible cell. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def markLoop : Routine R F := .repeatWhile (.less 19 18) 5 (markStep.code 5)
def markCost (n : ℕ) := n*(markStep.cost+2)+1

theorem mark_loop {I loc xs prev} {s : Mem} (inc : Membership s.heap I loc) (sub : xs ⊆ I.visible)
    (pm : ∀ a∈prev,a∈I.visible) (live : ∀ a∈xs,loc a∈s.heap.keys) (list_ : Links s.heap 6 (xs.map loc) .nil)
    (cur : s.reg 0=Publish.encode loc xs.head?) (last_ : s.reg 33=Publish.encode loc prev) (nil_ : s.reg 5=.nil)
    (stop : s.reg 1=.nil) (zero : s.reg 19=.scalar 0) (flag : collecting s) :
    ∃ u,markLoop.Runs s u (markCost xs.length) s.size ∧ u.heap=applyEdits s.heap (marks I loc prev xs) ∧ u.reg 2=s.reg 2 := by
  induction xs generalizing s prev with
  | nil =>
    have end_ : (Comparison.less 19 18).target s=some false := by
      simp [Comparison.target,zero,show s.reg 18=.scalar 0 by simpa [collecting,cur,Publish.encode,stop] using flag]
    exact ⟨s,by simpa [markCost,markLoop] using (Routine.while_done (reg:=5) (body:=markStep.code 5) end_),rfl,rfl⟩
  | cons p ps ih =>
    have pt : s.reg 0=.ptr (loc p) := cur
    have next : read s.heap (loc p) 6=some (Publish.encode loc ps.head?) := by simpa [nextAt,Publish.encode,Function.comp_def] using list_.1
    have go : (Comparison.less 19 18).target s=some true := by
      norm_num [Comparison.target,zero,show s.reg 18=.scalar 1 by simpa [collecting,pt,stop] using flag]
    obtain ⟨t,act,heap,after,parent,nextFlag,keep⟩ := markStep_exec inc (sub List.mem_cons_self) pm pt last_ nil_ (live _ List.mem_cons_self) next
    have clk := (markStep.sound 5 act).1
    have keys : t.heap.keys=s.heap.keys := heap ▸ set_keys ..
    have copy (a : ℕ) (f : Fin 9) (ne : f≠5) : read t.heap a f=read s.heap a f := by
      rw [heap,set_read (live _ List.mem_cons_self)];simp [ne]
    have owners : Membership t.heap I loc := by
      intro x hx d
      obtain ⟨w,rd,iff⟩ := inc x hx d
      exact ⟨w,(copy _ _ (by cases d <;> decide)).trans rd,iff⟩
    have linked : Links t.heap 6 (ps.map loc) .nil := list_.2.copy (fun a _ => copy a 6 (by decide))
    obtain ⟨u,tail,settled,head_⟩ := ih owners (fun _ m => sub (List.mem_cons_of_mem _ m))
      (fun _ h => Option.some.inj h ▸ sub List.mem_cons_self) (fun q m => keys ▸ live q (List.mem_cons_of_mem _ m))
      linked after parent ((keep 5 (by decide) (by decide) (by decide) (by decide)).trans nil_)
      ((keep 1 (by decide) (by decide) (by decide) (by decide)).trans stop)
      ((keep 19 (by decide) (by decide) (by decide) (by decide)).trans zero) nextFlag
    refine ⟨u,(Routine.while_step go clk tail).mono ?_ ?_,?_,head_.trans (keep 2 (by decide) (by decide) (by decide) (by decide))⟩
    · simp [markCost,Nat.add_mul];omega
    · simp [Store.size,keys]
    · simpa [heap,marks,applyEdits,Edit.apply] using settled

def enterMark : Code := .seq (assign (.clear 5)) <| .seq (assign (.clear 33)) <| .seq (assign (.clear 1)) <|
  .seq (set 19 0) <| .seq (.branch (.equal 2 5) (assign (.clear 0)) (load 2 0 0)) checkEnd

def setIncoming : Routine R F := .seq 5 (enterMark.code 5) markLoop

theorem mark_initial {I loc s} {ids} (inc : Membership s.heap I loc) (chain : Doubly s.heap (I.visible.map loc))
    (packet : Nodes (interface P) s.heap (s.reg 2) ids (I.visible.map loc)) (unique : (I.visible.map loc).Nodup)
    (live : ∀ q∈I.visible,loc q∈s.heap.keys) :
    ∃ u,setIncoming.Runs s u (enterMark.cost+1+markCost I.visible.length) s.size ∧
      u.heap=applyEdits s.heap (marks I loc none I.visible) ∧ Incoming u.heap I loc ∧
      Doubly u.heap (I.visible.map loc) ∧ u.reg 2=s.reg 2 := by
  let m := (((s.put 5 .nil).put 33 .nil).put 1 .nil).put 19 (.scalar 0)
  let b := m.put 0 (Publish.encode loc I.visible.head?)
  let t := b.put 18 (.scalar (if b.reg 0=b.reg 1 then 0 else 1))
  have grab : (Script.branch (.equal 2 5) (assign (.clear 0)) (load 2 0 0)).exec m=some b := by
    generalize at_ : s.reg 2=w at packet
    cases shape : I.visible with
    | nil =>
      rw [shape,List.map_nil] at packet
      cases packet
      simp [b,m,at_,shape,Script.exec,Comparison.target,assign,Atom.exec,Assignment.eval,Publish.encode,Store.put,Function.update]
    | cons q qs =>
      rw [shape,List.map_cons] at packet
      cases packet with
      | @cons i _ row ns _ lk data tail =>
        have ptr : m.reg 2=.ptr i := at_
        have read_ : read m.heap i 0=some (.ptr (loc q)) := by
          change row (0 : Fin 9)=.ptr (loc q) at data
          have lookup : s.heap.lookup i=some (show Fin 9→Word from row) := lk
          change (s.heap.lookup i).map (fun a => a 0)=some (.ptr (loc q));rw [lookup];exact congrArg some data
        simp [Script.exec,Comparison.target,ptr,show m.reg 5=.nil from rfl,read_exec (d:=0) ptr read_,b,shape,Publish.encode]
  have warm : enterMark.exec s=some t := by
    change (((Script.branch (.equal 2 5) (assign (.clear 0)) (load 2 0 0)).exec m).bind checkEnd.exec)=some t
    rw [grab];exact checked b
  obtain ⟨u,run,heap,kept⟩ := mark_loop (s:=t) inc (List.Subset.refl _) (prev:=none) (by simp) live chain.forward rfl rfl rfl rfl rfl
    (by simp [collecting,t,b,Store.put,Function.update])
  have ⟨begin_,sz⟩ := enterMark.sound 5 warm
  have final : u.heap=applyEdits s.heap (marks I loc none I.visible) := heap
  have same (a) (f : Fin 9) (ne : f≠5) : read u.heap a f=read s.heap a f := by rw [final];exact mark_frame _ _ _ _ _ _ _ (.inr ne)
  exact ⟨u,by simpa [setIncoming,sz] using Routine.seq_runs 5 begin_ run,final,final ▸ marks_incoming unique live,
    ⟨chain.forward.copy (fun a _ => same a 6 (by decide)),chain.backward.copy (fun a _ => same a 1 (by decide))⟩,kept⟩

end DCH.Merger.Physical.BridgeCode
