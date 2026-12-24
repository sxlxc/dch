module

public import DCH.Merger.Machine.BridgeLinks

/-! A native streaming pass over the returned packet reconnects both
old union guards and marks every new public vertex. Both guards may be
absent. An empty replacement still reconnects the two old guards. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open Publish (Allocated)
open scoped Classical

def optionalWrite (b : Reg) (f : Fin 9) (v : Reg) : Code := .branch (.equal b 5) .skip (putField b f v)

theorem optional_exec {s : Mem} {b v : Reg} {f : Fin 9} {a : Option ℕ} (at_ : s.reg b=name a) (nul : s.reg 5=.nil)
    (live : ∀ k∈a,k∈s.heap.keys) :
    (optionalWrite b f v).exec s=some {s with heap:=(Edit.mk a f (s.reg v)).apply s.heap} := by
  cases a with
  | none => simp [optionalWrite,Script.exec,Comparison.target,at_,nul,name,Edit.apply]
  | some i =>
    have ptr : s.reg b=.ptr i := at_
    have out := putField_exec (v:=v) (f:=f) ptr (live _ rfl)
    simp [optionalWrite,Script.exec,Comparison.target,ptr,nul,Edit.apply,out]

def rowStep : Code :=
  .seq (load 0 0 34) <| .seq (load 0 1 0) <|
  .seq (optionalWrite 33 6 34) <| .seq (putField 34 1 33) <|
  .seq (putField 34 2 34) <| .seq (assign (.copy 34 33)) checkEnd

def footStep : Code := .seq (optionalWrite 33 6 3) (optionalWrite 3 1 33)
def stitchLoop : Routine R F := .repeatWhile (.less 19 18) 5 (rowStep.code 5)

theorem row_exec {s : Mem} {i p : ℕ} {tail : Word} {prev : Option ℕ} (cur : s.reg 0=.ptr i)
    (data_ : read s.heap i 0=some (.ptr p)) (next : read s.heap i 1=some tail)
    (left : s.reg 33=name prev) (nul : s.reg 5=.nil) (stop : s.reg 1=.nil)
    (pv : p∈s.heap.keys) (lv : ∀ a∈prev,a∈s.heap.keys) :
    ∃ u,rowStep.exec s=some u ∧ u.heap=applyEdits s.heap (rowEdits prev p) ∧
      u.reg 0=tail ∧ u.reg 33=.ptr p ∧ collecting u ∧
      ∀ k,k≠0 → k≠18 → k≠33 → k≠34 → u.reg k=s.reg k := by
  let m := s.put 34 (.ptr p)
  let n := m.put 0 tail
  have rd : (load 0 0 34).exec s=some m := read_exec cur data_
  have nx : (load 0 1 0).exec m=some n := read_exec cur next
  let a : Mem := {n with heap:=(Edit.mk prev 6 (.ptr p)).apply s.heap}
  have link : (optionalWrite 33 6 34).exec n=some a := optional_exec left nul lv
  let b : Mem := {a with heap:=setField a.heap p 1 (name prev)}
  have live : p∈a.heap.keys := by simpa [a] using pv
  have prev_ : (putField 34 1 33).exec a=some b := by
    have out := putField_exec (s:=a) (b:=34) (v:=33) (f:=1) (a:=p) (by simp [a,n,m,Store.put,Function.update]) live
    simpa only [b,show a.reg 33=name prev from left] using out
  let c : Mem := {b with heap:=setField b.heap p 2 (.ptr p)}
  have flag : (putField 34 2 34).exec b=some c := putField_exec (by simp [b,a,n,m,Store.put,Function.update]) (by simpa [b,set_keys] using live)
  let d := c.put 33 (.ptr p)
  let u := d.put 18 (.scalar (if tail=.nil then 0 else 1))
  have finish : checkEnd.exec d=some u := by simpa [u,show d.reg 0=tail from rfl,show d.reg 1=.nil from stop] using checked d
  refine ⟨u,?_,rfl,rfl,rfl,?_,?_⟩
  · simp only [rowStep,Script.exec,rd,nx,link,prev_,flag,Option.bind_some,assign,Atom.exec,Assignment.eval]
    exact finish
  · simp [collecting,u,Store.put,Function.update,show d.reg 0=tail from rfl,show d.reg 1=.nil from stop]
  · intro k h0 h18 h33 h34
    simp [u,d,c,b,a,n,m,Store.put,Function.update_of_ne,h0,h18,h33,h34]

theorem foot_exec {s : Mem} {l r : Option ℕ} (left : s.reg 33=name l) (right : s.reg 3=name r) (nul : s.reg 5=.nil)
    (lv : ∀ a∈l,a∈s.heap.keys) (rv : ∀ a∈r,a∈s.heap.keys) :
    footStep.exec s=some {s with heap:=applyEdits s.heap (lastEdits l r)} := by
  let t : Mem := {s with heap:=(Edit.mk l 6 (name r)).apply s.heap}
  have first : (optionalWrite 33 6 3).exec s=some t := by simpa [t,right] using (optional_exec (v:=3) (f:=6) left nul lv)
  have last := optional_exec (s:=t) (b:=3) (v:=33) (f:=1) right nul (fun a ha => by simpa [t] using rv a ha)
  simpa [footStep,Script.exec,first,t,lastEdits,applyEdits,left] using last

def trailing (p : Option ℕ) (xs : List ℕ) := xs.getLast?.or p

def stitchCost (n : ℕ) := n*(rowStep.cost+2)+1

theorem stitch_loop {P : Routine R F} {base : Storage} {s : Mem} {whole ids xs} {left right : Option ℕ}
    (al : Allocated base s.heap whole) (infix_ : ids⊆whole) (nodes : Nodes (interface P) s.heap (s.reg 0) ids xs)
    (lv : ∀ a∈left.toList++xs++right.toList,a∈base.keys) (prev : s.reg 33=name left) (guard_ : s.reg 3=name right)
    (stop : s.reg 1=.nil) (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (flag : collecting s) :
    ∃ u,stitchLoop.Runs s u (stitchCost xs.length) s.size ∧
      footStep.exec u=some {u with heap:=applyEdits s.heap (stitch left right xs)} ∧ u.reg 2=s.reg 2 := by
  induction xs generalizing s base whole left ids with
  | nil =>
    generalize cur : s.reg 0=w at nodes
    cases nodes with | nil =>
      have no : (Comparison.less 19 18).target s=some false := by
        simp [Comparison.target,zero,show s.reg 18=.scalar 0 by simpa [collecting,cur,stop] using flag]
      refine ⟨s,by simpa [stitchCost,stitchLoop] using (Routine.while_done (reg:=5) (body:=rowStep.code 5) no),?_,rfl⟩
      apply foot_exec prev guard_ nul <;> intro a h <;> apply base_live al <;> apply lv <;> simp_all
  | cons p xs ih =>
    generalize atAddr : s.reg 0=w at nodes
    cases nodes with
    | @cons i _ row ns _ lk val tail =>
      have cur : s.reg 0=.ptr i := atAddr
      have pLive : p∈base.keys := lv p (by simp)
      have lLive (a) (hi : a∈left) := lv a (List.mem_append_left _ (List.mem_append_left _ (Option.mem_toList.mpr hi)))
      have lookup : s.heap.lookup i=some (show Fin 9→Word from row) := lk
      have data_ : read s.heap i 0=some (.ptr p) := by change row (0 : Fin 9)=.ptr p at val;unfold FingerTree.Code.read;rw [lookup];exact congrArg some val
      have next : read s.heap i 1=some (row (1 : Fin 9)) := by unfold FingerTree.Code.read;rw [lookup];rfl
      have go : (Comparison.less 19 18).target s=some true := by
        norm_num [Comparison.target,zero,show s.reg 18=.scalar 1 by simpa [collecting,cur,stop] using flag]
      obtain ⟨t,ev,heap,nxt,newPrev,ready,save⟩ := row_exec cur data_ next prev nul stop (base_live al pLive) (fun a one => base_live al (lLive a one))
      let change_ := rowEdits left p
      have valid (e) (he : e∈change_) (a) (ha : a∈e.addr) : a∈base.keys :=
        stitch_live base left right (p::xs) lv e (List.mem_append_left _ he) a ha
      obtain ⟨alloc,unchanged⟩ := mirror_list al change_ valid
      have after : Allocated (applyEdits base change_) t.heap whole := heap ▸ alloc
      have tail' : Nodes (interface P) t.heap (t.reg 0) ns xs := by
        rw [nxt,heap]
        exact nodes_same P tail (fun a ha => unchanged a (infix_ (.tail i ha)))
      have frame (k : Reg) (a : k≠0) (b : k≠18) (c : k≠33) (d : k≠34) := save k a b c d
      obtain ⟨u,last,finished,held⟩ := ih (left:=some p) after (fun _ x => infix_ (.tail i x)) tail'
        (fun a ha => by simp only [edits_keys];apply lv;simp_all) newPrev
        ((frame 3 (by decide) (by decide) (by decide) (by decide)).trans guard_)
        ((frame 1 (by decide) (by decide) (by decide) (by decide)).trans stop)
        ((frame 5 (by decide) (by decide) (by decide) (by decide)).trans nul)
        ((frame 19 (by decide) (by decide) (by decide) (by decide)).trans zero) ready
      have ⟨body,size⟩ := rowStep.sound 5 ev
      refine ⟨u,(Routine.while_step go body last).mono ?_ (by simp [size]),?_,held.trans (frame 2 (by decide) (by decide) (by decide) (by decide))⟩
      · simp [stitchCost,Nat.add_mul];omega
      · simpa [heap,stitch,applyEdits,List.foldl_append] using finished

end DCH.Merger.Physical.BridgeCode
