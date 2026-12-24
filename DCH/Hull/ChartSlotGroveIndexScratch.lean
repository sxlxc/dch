module

public import DCH.JoinDelete.SlotSplice
public import DCH.Machine.Call
import Mathlib.Tactic

/-! The output-chain backup sweep uses field seven on the returned cells only.
In particular the level header never receives a backup locator. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.SlotSplice.Scratch
open PointerMachine FingerTree.Code Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Local)
open scoped Classical

theorem same {R F : ℕ} {P : Routine R F} {a b c : Store R F} {k l p q : ℕ}
    (one : P.Runs a b k p) (two : P.Runs a c l q) : b=c := by
  obtain ⟨v,hv,c₁,_⟩ := one.call
  obtain ⟨w,hw,c₂,_⟩ := two.call
  exact hv.symm.trans ((congrArg P.memory (c₁.unique c₂).1).trans hw)

private theorem thread_frame {h k node xs f} (fr : Preserves h k f) (sep : f≠0 ∧ f≠1 ∧ f≠8)
    (src : Thread h node xs) : Thread k node xs :=
  ⟨src.forward.copy (fun _ _ => fr.2 _ 1 sep.2.1.symm),src.backward.copy (fun _ _ => fr.2 _ 8 sep.2.2.symm),src.unique,
    fr.chain sep.1.symm sep.2.1.symm sep.2.1.symm src.cells⟩

private theorem interval {h node pre fresh post} (th : Thread h node (pre++fresh++post)) :
    Links h 1 (fresh.map Cell.addr) (ptr (headAddr post)) := by
  have links : Links h 1 ((node::pre.map Cell.addr)++(fresh.map Cell.addr++post.map Cell.addr)) .nil := by
    simpa using th.forward
  have suffix_ := ((links_append ..).mp links).2
  simpa only [lastWord_head] using ((links_append ..).mp suffix_).1

theorem kept {m exit_ : Local} {cost peak : ℕ} (issued : program.Runs m exit_ cost peak) (node : ℕ) (pre post fresh : List Cell) (v : Cell) (loc : ℕ→ℕ)
    (src : Thread m.heap node (pre++v::post)) (packet : Chain m.heap 1 fresh)
    (handles : ∀ i∈fresh.map Cell.addr,FingerTree.Code.read m.heap i 3=some (.ptr (loc i)))
    (apart : (fresh.map Cell.addr).Disjoint (node::(pre++v::post).map Cell.addr))
    (old : m.reg 0=.ptr v.addr) (add : m.reg 1=head fresh) (root : m.reg 9=.ptr node) :
    FingerTree.Code.read exit_.heap node 7=FingerTree.Code.read m.heap node 7 := by
  let ids := fresh.map Cell.addr
  let data := fun i => Word.ptr (loc i)
  let z := (m.put 2 (head fresh)).put 3 .nil
  have enter : init.exec m=some z := by simp [init,ops,Script.exec,Atom.exec,Assignment.eval,add,z]
  obtain ⟨k,save,saved,backup,saveAway,regs⟩ := FieldSweep.program_runs 3 7 ids .nil z data packet.nodup
    (by decide) (by decide) (chain_fields packet) (by cases fresh <;> simp [z,Store.put,Function.update,ids,nextAt,head])
    (by simp [z,Store.put]) (by simp) handles
  let input : Memory := ⟨k.reg,k.heap⟩
  have tree := thread_frame saved (by decide) src
  have chain := saved.chain (by decide) (by decide) (by decide) packet
  have ptrOld : input.regs 0=.ptr v.addr := (regs 0 (by decide) (by decide)).trans old
  have ptrIn : input.regs 1=head fresh := (regs 1 (by decide) (by decide)).trans add
  have ptrRoot : input.regs 9=.ptr node := (regs 9 (by decide) (by decide)).trans root
  have prevIn (i) (hi : i∈lastAddr pre) : i∈(pre++v::post).map Cell.addr :=
    List.map_append .. ▸ List.mem_append_left _ (lastAddr_mem hi)
  have nextIn (i) (hi : i∈headAddr post) : i∈(pre++v::post).map Cell.addr := by
    rw [List.map_append,List.map_cons];exact List.mem_append_right _ (.tail _ (headAddr_mem hi))
  obtain ⟨out,run,eff⟩ := SourceSplice.run false input node v.addr (lastAddr pre) (headAddr post) fresh
    ptrOld ptrIn ptrRoot tree.neighbors.1 tree.neighbors.2 chain (maybeLive tree prevIn) (maybeLive tree nextIn)
  let u : Local := ⟨out.regs,out.heap⟩
  have halt : LeafRemove.splice.code (final_ false)=.halt := by
    rw [show LeafRemove.splice.code _=text_ false (final_ false) from rfl,text_,final_,Link.right_code,
      show Flow.instruction SourceSplice.blocks (Flow.entry SourceSplice.blocks 9)=.halt from
        Flow.halt SourceSplice.blocks (b:=9) rfl rfl out];rfl
  have core : LeafRemove.splice.Runs k u (7*fresh.length+21) k.size := ⟨_,halt,run⟩
  have edited := tree.replace chain apart eff
  let first := firstWord fresh (headAddr post)
  let stop := ptr (headAddr post)
  let j := (u.put 2 first).put 3 stop
  have warm : restart.exec u=some j := by simp [restart,ops,Script.exec,Atom.exec,Assignment.eval,show u.reg 7=first from eff.first,
    show u.reg 4=stop from eff.successor,j,Store.put,Function.update]
  have before (i) (hi : i∈ids) : Word.ptr i≠stop := by
    cases eq : headAddr post with
    | none => simp [stop,eq,ptr]
    | some b =>
      intro same
      have ib : i=b := Word.ptr.inj (by simpa [stop,eq,ptr] using same)
      exact apart hi (.tail _ (ib ▸ nextIn _ eq))
  have atFirst : j.reg 2=nextAt ids stop := by
    simp [j,Store.put,Function.update,ids,nextAt_head,first,stop]
  obtain ⟨n,fix_,fixed,fields,untouched,kept⟩ := FieldSweep.program_runs 7 3 ids stop j data packet.nodup
    (by decide) (by decide) (interval edited) atFirst (by simp [j,Store.put]) before (fun i hi =>
      (SharedHandle.splice_fields eff i 7 (by decide) (.inr (by decide))).trans (backup i hi))
  let last := n.put 0 first
  have finish_ : return_.exec n=some last := by simp [return_,assign,Script.exec,Atom.exec,Assignment.eval,last,
    show n.reg 7=first from (kept 7 (by decide) (by decide)).trans eff.first]
  have done_ := Routine.seq_runs 0 (init.sound 0 enter).1 (Routine.seq_runs 0 save (Routine.seq_runs 0 core
    (Routine.seq_runs 0 (restart.sound 0 warm).1 (Routine.seq_runs 0 fix_ (return_.sound 0 finish_).1))))
  have sameExit := same issued done_
  subst exit_
  have free : node∉ids := fun hi => apart hi List.mem_cons_self
  have origin : FingerTree.Code.read k.heap node 7=FingerTree.Code.read m.heap node 7 := by
    simp [FingerTree.Code.read,saveAway _ free,z,Store.put]
  have next : FingerTree.Code.read n.heap node 7=FingerTree.Code.read out.heap node 7 :=
    fixed.2 _ 7 (by decide)
  exact next.trans ((SharedHandle.splice_fields eff node 7 (by decide) (.inr (by decide))).trans origin)

end DCH.JoinDelete.Physical.SlotSplice.Scratch
