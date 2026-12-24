module

import all DCH.JoinDelete.LocatorBatch
public import DCH.JoinDelete.LocatorPushFlags
import Mathlib.Tactic

/-! Replay a single iteration and use the unique return of the original tail to keep track of the base visibility bit. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.LocatorStack
open PointerMachine FingerTree.Code Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Local)
open scoped Classical

private theorem loop_flags (xs : List Cell) (m : Local) (slots : Point→List ℕ) (stop first retired : Word) (node : ℕ)
    (ind : Independent slots xs) (before : ∀ c∈xs,Before m.heap slots c)
    (thread : Links m.heap 1 (xs.map Cell.addr) stop) (away : ∀ c∈xs,Word.ptr c.addr≠stop)
    (cursor : Cursor m (nextAt (xs.map Cell.addr) stop) stop first retired node) {out : Local} {fee peak : ℕ}
    (exec : batchLoop.Runs m out fee peak) : FlagsKept m.heap out.heap := by
  induction xs generalizing m out fee peak with
  | nil =>
    have ⟨a,b,_,_,mark,root⟩ := cursor
    have halt : (Comparison.equal 8 9).target m=some false := by simp [Comparison.target,mark,root,nextAt]
    rw [same_end exec (Routine.while_done (reg:=0) (body:=visit) halt)]
    exact fun _ _ _ => rfl
  | cons c xs ih =>
    obtain ⟨at_,bound,ret,hd,test,root⟩ := cursor
    change m.reg 4=.ptr c.addr at at_
    have ne := away c List.mem_cons_self
    have go : (Comparison.equal 8 9).target m=some true := by simp [Comparison.target,test,root,nextAt,ne]
    have first_ := before c List.mem_cons_self
    obtain ⟨row,lk,point⟩ := fetch first_.base
    let u : Local := ⟨(m.put 0 (.ptr c.addr)).reg,m.heap.insert c.addr (Function.update row 2 (.ptr node))⟩
    have setOwner : own.exec m=some u := by
      simp [own,ops,Script.exec,Atom.exec,Assignment.eval,at_,root,lk,u,Store.put,Function.update]
    have fr : Preserves m.heap u.heap 2 := .edit lk ..
    have stack : Stack u.heap c.base (slots c.point) := ⟨first_.stack.down.copy (fun _ _ => fr.2 _ 5 (by decide)),
      first_.stack.up.copy (fun _ _ => fr.2 _ 4 (by decide)),fun i hi => (fr.2 i 0 (by decide)).trans (first_.stack.bases i hi),first_.stack.unique⟩
    obtain ⟨k,pushed,after_,keys,field,elsewhere,regs⟩ := push_runs u c.base c.addr _ stack first_.fresh
      (by simp [u,Store.put]) ((fr.2 _ 0 (by decide)).trans first_.base)
    have arm : BatchFrame m.heap k.heap slots [c] := by
      refine ⟨keys.trans fr.1.symm,fun i f n2 n4 n5 => (field i f n4 n5).trans (fr.2 i f n2),?owner,?_⟩
      case owner =>
        intro i bad
        have ne : i≠c.addr := by simpa using bad
        exact (field i 2 (by decide) (by decide)).trans (by simp [u,FingerTree.Code.read,Finmap.lookup_insert_of_ne,ne])
      intro i dis f
      have no := dis c List.mem_cons_self
      have dif : i≠c.addr ∧ i≠c.base ∧ i∉slots c.point := by simpa [region] using no
      exact (elsewhere i dif.1 dif.2.1 (fun h => dif.2.2 (List.mem_of_mem_head? h)) f).trans
        (by simp [u,FingerTree.Code.read,Finmap.lookup_insert_of_ne,dif.1])
    have far := (List.pairwise_cons.mp ind).1
    have before' (e) (he : e∈xs) : Before k.heap slots e := by
      have untouched (i) (hi : i∈region slots e) (f) := arm.outside i (fun a ha => by
        obtain rfl : a=c := by simpa using ha
        exact fun bad => far e he bad hi) f
      have old := before e (.tail _ he)
      exact ⟨old.stack.transport (fun i yes => untouched i (.tail _ yes)),old.fresh,
        (untouched e.addr List.mem_cons_self 0).trans old.base⟩
    have next := (arm.fields c.addr 1 (by decide) (by decide) (by decide)).trans thread.1
    obtain ⟨br,bl,nxt⟩ := fetch next
    let word := nextAt (xs.map Cell.addr) stop
    let w := (k.put 4 word).put 3 .nil
    let z := w.put 8 (if word=stop then .nil else .ptr node)
    have high (j : Fin 10) (h : 4≤j.val) : k.reg j=m.reg j :=
      (regs j h).trans (by change (m.put 0 _).reg j=_;apply Function.update_of_ne;intro e;subst j;contradiction)
    have advance : forward.exec k=some z := by
      have clear := check_exec w word stop node (by simp [w,Store.put,Function.update])
        (by simpa [w,Store.put,Function.update,high 5 (by decide)] using bound)
        (by simp [w,Store.put]) (by simpa [w,Store.put,Function.update,high 9 (by decide)] using root)
      simp [forward,ops,Script.exec,Atom.exec,Assignment.eval,high 4 (by decide),at_,bl,nxt,w,word,z] at clear ⊢
      exact clear
    have cz : Cursor z word stop first retired node := ⟨by simp [z,w,Store.put,Function.update],
      (high 5 (by decide)).trans bound,(high 6 (by decide)).trans ret,(high 7 (by decide)).trans hd,
      by simp [z,Store.put],(high 9 (by decide)).trans root⟩
    obtain ⟨n,rest,_,_,_⟩ := loop_runs xs z slots stop first retired node (List.pairwise_cons.mp ind).2 before'
      (thread.2.copy fun i _ => arm.fields i 1 (by decide) (by decide) (by decide)) (fun q h => away q (.tail _ h)) cz
    have visit_ := Routine.seq_runs 0 (own.sound 0 setOwner).1 (Routine.seq_runs 0 pushed (forward.sound 0 advance).1)
    have run := Routine.while_step go visit_ rest
    rw [same_end exec run]
    intro i x scalar
    have flag := push_flags u c.base c.addr _ stack (by simp [u,Store.put])
      ((fr.2 _ 0 (by decide)).trans first_.base) pushed i x ((fr.2 _ 0 (by decide)).trans scalar)
    have later := ih z (List.pairwise_cons.mp ind).2 before'
      (thread.2.copy fun i _ => arm.fields i 1 (by decide) (by decide) (by decide))
      (fun q h => away q (.tail _ h)) cz rest i x
      ((arm.fields _ 0 (by decide) (by decide) (by decide)).trans scalar)
    exact later.trans (flag.trans (fr.2 _ 4 (by decide)))

theorem batch_flags (m : Local) (xs : List Cell) (slots : Point→List ℕ) (stop : Word) (node : ℕ)
    (ind : Independent slots xs) (before : ∀ c∈xs,Before m.heap slots c)
    (chain : Links m.heap 1 (xs.map Cell.addr) stop) (away : ∀ c∈xs,Word.ptr c.addr≠stop)
    (arg : m.reg 0=nextAt (xs.map Cell.addr) stop) (guard_ : m.reg 3=stop) (root : m.reg 9=.ptr node) {out : Local} {fee peak : ℕ}
    (exec : batch.Runs m out fee peak) : FlagsKept m.heap out.heap := by
  let w := (((m.put 4 (m.reg 0)).put 5 stop).put 7 (m.reg 0)).put 3 .nil
  let u := w.put 8 (if m.reg 0=stop then .nil else .ptr node)
  have warm : start.exec m=some u := by
    have go := check_exec w (m.reg 0) stop node (by simp [w,Store.put,Function.update]) (by simp [w,Store.put,Function.update])
      (by simp [w,Store.put]) root
    simp [start,ops,Script.exec,Atom.exec,Assignment.eval,guard_,w,u,Store.put,Function.update] at go ⊢;exact go
  have cu : Cursor u (nextAt (xs.map Cell.addr) stop) stop (m.reg 0) (m.reg 6) node := by
    rw [←arg];exact ⟨by simp [u,w,Store.put,Function.update],by simp [u,w,Store.put,Function.update],rfl,
      by simp [u,w,Store.put,Function.update],by simp [u,Store.put],root⟩
  obtain ⟨k,loop_,c,frame,done_⟩ := loop_runs xs u slots stop (m.reg 0) (m.reg 6) node ind before chain away cu
  let n := (k.put 0 (m.reg 0)).put 3 stop
  have end_ : restore.exec k=some n := by simp [restore,ops,Script.exec,Atom.exec,Assignment.eval,c.2.2.2.1,c.2.1,n,Store.put,Function.update]
  have run := Routine.seq_runs 0 (start.sound 0 warm).1 (Routine.seq_runs 0 loop_ (restore.sound 0 end_).1)
  rw [same_end exec run]
  exact loop_flags (out:=k) xs u slots stop (m.reg 0) (m.reg 6) node ind before chain away cu loop_

end DCH.JoinDelete.Physical.LocatorStack
