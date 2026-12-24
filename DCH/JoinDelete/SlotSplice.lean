module

public import DCH.JoinDelete.FieldSweep
import Mathlib.Tactic

/-! Install a raw merger report into the resident horizontal list of level
occurrences. Each reported cell becomes a permanent slot. Its locator is
saved in its spare seventh field while the shared splice sets up the two
horizontal links, then restored in the guarded result interval. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.SlotSplice
open PointerMachine FingerTree.Code Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Local)
open scoped Classical
abbrev Code := Script 10 9

def init : Code := ops [.assignment (.copy 1 2),.assignment (.clear 3)]
def restart : Code := ops [.assignment (.copy 7 2),.assignment (.copy 4 3)]
def return_ : Code := assign (.copy 7 0)
def program : Routine 10 9 := .seq 0 (init.code 0) (.seq 0 (FieldSweep.program 3 7)
  (.seq 0 LeafRemove.splice (.seq 0 (restart.code 0) (.seq 0 (FieldSweep.program 7 3) (return_.code 0)))))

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

private theorem preserve_payload {h k : Storage} {f : Fin 9} (fr : Preserves h k f)
    (zero : (0 : Fin 9)≠f) (one : (1 : Fin 9)≠f) {c : Cell} (v : HasPayload h c) : HasPayload k c := by
  obtain ⟨s,r,lk,x,y⟩ := v
  have xx : FingerTree.Code.read h c.base 0=some (.scalar c.point.1) := by simp [FingerTree.Code.read,lk,x]
  have yy : FingerTree.Code.read h c.base 1=some (.scalar c.point.2) := by simp [FingerTree.Code.read,lk,y]
  obtain ⟨row,stored,vx⟩ := fetch ((fr.2 _ 0 zero).trans xx)
  exact ⟨(fr.2 _ 0 zero).trans s,row,stored,vx,by simpa [FingerTree.Code.read,stored] using (fr.2 _ 1 one).trans yy⟩

private theorem splice_away {m n : Memory} {root pre post fresh} {v : Cell}
    (th : Thread m.heap root (pre++v::post)) (ch : Chain m.heap 1 fresh)
    (eff : Result false m n root v.addr (lastAddr pre) (headAddr post) fresh)
    (i : ℕ) (apart : i∉root::(pre++v::post).map Cell.addr) (free : i∉fresh.map Cell.addr) (f : Fin 9) :
    FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f := by
  obtain ⟨k,frame,_,eq⟩ := eff.written
  have left (a) (ha : a∈lastAddr pre) : a∈(pre++v::post).map Cell.addr := by
    rw [List.map_append];exact List.mem_append_left _ (lastAddr_mem ha)
  have right (a) (ha : a∈headAddr post) : a∈(pre++v::post).map Cell.addr := by
    rw [List.map_append,List.map_cons];exact List.mem_append_right _ (.tail _ (headAddr_mem ha))
  have ng (g : Option ℕ) (inside : ∀ a∈g,a∈(pre++v::post).map Cell.addr) : i≠g.getD root := by
    cases g with
    | none => exact fun e => apart (e ▸ List.mem_cons_self)
    | some a => exact fun e => apart (.tail _ (e ▸ inside a rfl))
  rw [eq,linked_read root _ _ fresh (frame.keys ▸ maybeLive th left) (frame.keys ▸ maybeLive th right)
    (fun a ha => frame.keys ▸ ch.live _ (lastAddr_mem ha))]
  simpa [ng _ left,ng _ right,show i∉lastAddr fresh from fun h => free (lastAddr_mem h)] using frame.field i f (.inl free)

theorem program_runs (m : Local) (node : ℕ) (pre post fresh : List Cell) (v : Cell) (loc : ℕ→ℕ)
    (src : Thread m.heap node (pre++v::post)) (packet : Chain m.heap 1 fresh)
    (handles : ∀ i∈fresh.map Cell.addr,FingerTree.Code.read m.heap i 3=some (.ptr (loc i)))
    (apart : (fresh.map Cell.addr).Disjoint (node::(pre++v::post).map Cell.addr))
    (old : m.reg 0=.ptr v.addr) (add : m.reg 1=head fresh) (root : m.reg 9=.ptr node) :
    ∃ n, program.Runs m n (19*fresh.length+39) m.size ∧ n.heap.keys=m.heap.keys ∧
      Thread n.heap node (pre++fresh++post) ∧ n.reg 0=firstWord fresh (headAddr post) ∧
      n.reg 3=ptr (headAddr post) ∧ n.reg 6=.ptr v.addr ∧ n.reg 9=.ptr node ∧
      FingerTree.Code.read n.heap v.addr 8=some (ptr (lastAddr pre)) ∧
      (∀ q,HasPayload m.heap q → HasPayload n.heap q) ∧
      (∀ i∈fresh.map Cell.addr,FingerTree.Code.read n.heap i 3=some (.ptr (loc i))) ∧
      (∀ i f,f≠1 → f≠8 → f≠7 → (i∉fresh.map Cell.addr ∨ (f≠3 ∧ f≠4)) →
        FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f) ∧
      (∀ i,i∉node::(pre++v::post).map Cell.addr → i∉fresh.map Cell.addr → ∀ f,
        FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f) := by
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
  have sizeK : k.size=m.size := congrArg Finset.card saved.1.symm
  have sizeU : u.size=k.size := congrArg Finset.card eff.keys
  have szN : n.size=u.size := congrArg Finset.card fixed.1.symm
  have done_ := Routine.seq_runs 0 (init.sound 0 enter).1 (Routine.seq_runs 0 save (Routine.seq_runs 0 core
    (Routine.seq_runs 0 (restart.sound 0 warm).1 (Routine.seq_runs 0 fix_ (return_.sound 0 finish_).1))))
  have pred : FingerTree.Code.read u.heap v.addr 8=some (ptr (lastAddr pre)) := by
    obtain ⟨h,frame,_,eq⟩ := eff.written
    have oldMem : v.addr∈(pre++v::post).map Cell.addr := List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self)
    have freshAway : v.addr∉fresh.map Cell.addr := by
      intro hx;exact apart hx (.tail _ oldMem)
    have different : v.addr≠(headAddr post).getD node := by
      cases e : headAddr post with
      | none =>
        intro no;change v.addr=node at no;exact (List.nodup_cons.mp src.unique).1 (no ▸ oldMem)
      | some a =>
        have nd : ((pre.map Cell.addr)++v.addr::post.map Cell.addr).Nodup := by simpa using (List.nodup_cons.mp src.unique).2
        exact fun no => (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (no ▸ headAddr_mem e)
    change FingerTree.Code.read out.heap _ _=_
    rw [eq,linked_read node _ _ fresh (frame.keys ▸ maybeLive tree prevIn) (frame.keys ▸ maybeLive tree nextIn)
      (fun a ha => frame.keys ▸ chain.live _ (lastAddr_mem ha))]
    simpa [different] using (frame.field v.addr 8 (.inl freshAway)).trans tree.neighbors.1
  refine ⟨last,done_.mono ?_ ?_,fixed.1.symm.trans (eff.keys.trans saved.1.symm),thread_frame fixed (by decide) edited,
    by simp [last,Store.put,first],?_,?_,?_,(fixed.2 _ 8 (by decide)).trans pred,
    fun q hq => preserve_payload fixed (by decide) (by decide) (eff.payload tree chain q (preserve_payload saved (by decide) (by decide) hq)),fields,?_,?_⟩
  · change 4+1+(6*ids.length+1+1+(7*fresh.length+21+1+(4+1+(6*ids.length+1+1+1))))≤_
    simp [ids];omega
  · change max m.size (max m.size (max k.size (max u.size (max u.size n.size))))≤_
    simp [szN,sizeU,sizeK]
  · exact (kept 3 (by decide) (by decide)).trans (by simp [j,Store.put,stop])
  · exact (kept 6 (by decide) (by decide)).trans eff.removed
  · exact (kept 9 (by decide) (by decide)).trans eff.header
  · intro i f n1 n8 n7 safe
    have orig := SharedHandle.splice_fields eff i f ⟨n1,n8⟩ (safe.imp_right (fun h => ⟨h.1,h.2,n8⟩))
    have after_ : FingerTree.Code.read n.heap i f=FingerTree.Code.read j.heap i f := by
      rcases safe with away|other
      · simp [FingerTree.Code.read,untouched i away]
      · exact fixed.2 i f other.1
    exact after_.trans (orig.trans (saved.2 i f n7))
  · intro i oldAway freshAway f
    have one : FingerTree.Code.read n.heap i f=FingerTree.Code.read u.heap i f := by
      simp [FingerTree.Code.read,untouched i freshAway,j,Store.put]
    have two : FingerTree.Code.read k.heap i f=FingerTree.Code.read m.heap i f := by
      simp [FingerTree.Code.read,saveAway i freshAway,z,Store.put]
    exact one.trans ((splice_away tree chain eff i oldAway freshAway f).trans two)

end DCH.JoinDelete.Physical.SlotSplice
