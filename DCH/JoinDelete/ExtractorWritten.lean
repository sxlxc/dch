module

public import DCH.JoinDelete.ForkPublish
public import DCH.JoinDelete.JoinStacks
import Mathlib.Tactic

/-! Publication only writes the retained caller region and the new packet. Coordinate payloads remain readable. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Local Mem Code)
open scoped Classical

private theorem stack_eq {h : Storage} {b : ℕ} {xs ys : List ℕ}
    (l : Links h 5 (b::xs) .nil) (r : Links h 5 (b::ys) .nil) : xs=ys := by
  induction xs generalizing b ys with
  | nil =>
    have eq := Option.some.inj (l.1.symm.trans r.1)
    cases ys <;> simp [nextAt] at eq ⊢
  | cons a xs ih =>
    have eq := Option.some.inj (l.1.symm.trans r.1)
    cases ys with
    | nil => simp [nextAt] at eq
    | cons c ys =>
      have ac : a=c := by simpa [nextAt] using eq
      subst c
      exact congrArg (List.cons a) (ih l.2 r.2)

theorem publish_preserving {caller : Storage} {resident : Storage → Prop} {d : Directory} {live loc} (m : Mem) (L : List Point)
    (node : ℕ) (pre post : List Cell) (v : Cell) (slot : m.reg 2=.ptr v.addr)
    (distinct : L.Nodup) (absent : v.point∉L) (return_ : Transfer d m.heap L (m.reg 0) loc (fun k => Extends caller k ∧ resident k))
    (frameOf : LevelFrame caller d live L node pre post v) :
    ∃ (n : Mem) (xs : List Cell) (slots : Point→List ℕ), publish.Runs m n (56*L.length+78) m.size ∧ n.heap.keys=m.heap.keys ∧
      Thread n.heap node (pre++xs++post) ∧ xs.map Cell.point=L ∧ n.reg 0=firstWord xs (headAddr post) ∧
      (∀ c∈xs,c.base=d.base c.point ∧ FingerTree.Code.read n.heap c.addr 3=some (.ptr (loc.locate c.point))) ∧
      TombstoneFlush.Span n.heap d live node (ptr (headAddr post)) L (n.reg 0) ∧
      n.reg 3=ptr (headAddr post) ∧ n.reg 6=.ptr v.addr ∧ n.reg 9=.ptr node ∧
      FingerTree.Code.read n.heap v.addr 8=some (ptr (lastAddr pre)) ∧
      FingerTree.Code.read n.heap node 2=some (.scalar (pre.length+post.length+L.length : ℕ)) ∧
    Detached d n.heap v.point v.addr ∧ (∀ c∈xs,LocatorStack.After n.heap slots node c) ∧
    m.reg 0=head xs ∧ Chain m.heap 1 xs ∧
    (∃k,resident k ∧ Extends k m.heap ∧ (∀i∈xs.map Cell.addr,i∉k.keys)) ∧
    (∀q,HasPayload m.heap q → HasPayload n.heap q) ∧
    (∀i,i≠node → i∉xs.map Cell.addr → FingerTree.Code.read n.heap i 2=FingerTree.Code.read m.heap i 2) ∧
    FingerTree.Code.read n.heap node 3=FingerTree.Code.read m.heap node 3 ∧
    ((∀q∈L,∃slots,LocatorStack.Stack caller (d.base q) slots ∧ node∉d.base q::slots) →
      FingerTree.Code.read n.heap node 4=FingerTree.Code.read m.heap node 4) ∧
    (∀i,i∉caller.keys → i∉xs.map Cell.addr → ∀f,FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f) ∧
    (∀ i,i∉node::(pre++v::post).map Cell.addr → (∀ c∈xs,i∉LocatorStack.region slots c) → ∀ f,
        FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f) := by
  obtain ⟨stored,xs,⟨more,state⟩,kept,hd,ch,pts,pub_,fresh⟩ := return_.contents
  have firstHead := hd
  let h := caller
  have ext : Extends h m.heap := fun i r found => kept i r (more i r found)
  have new_ (i) (hi : i∈xs.map Cell.addr) (mem : i∈h.keys) : False := by
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp mem))
    exact fresh i hi (Finmap.mem_of_lookup_eq_some (more i _ lk))
  have level := frameOf
  have tree := level.thread.extend ext
  obtain ⟨row,lk,r2⟩ := fetch (SourceSplice.Extends.read ext level.owner)
  let z := ((m.put 1 (head xs)).put 0 (.ptr v.addr)).put 9 (.ptr node)
  have args : spliceArgs.exec m=some z := by
    simp [spliceArgs,ops,Script.exec,Atom.exec,Assignment.eval,slot,hd,lk,r2,z,Store.put,Function.update]
  have residentRows (i) (hi : i∈node::(pre++v::post).map Cell.addr) : i∈h.keys := by
    rcases List.mem_cons.mp hi with rfl|old
    · obtain ⟨_,hdr,_⟩ := fetch level.thread.forward.1
      exact Finmap.mem_of_lookup_eq_some hdr
    · exact level.thread.cells.live i old
  let which : ℕ→ℕ := fun i =>
    if e : ∃ c∈xs,c.addr=i then loc.locate (Classical.choose e).point else 0
  have agree (c : Cell) (hc : c∈xs) : which c.addr=loc.locate c.point := by
    have exists_ : ∃ q∈xs,q.addr=c.addr := ⟨c,hc,rfl⟩
    obtain ⟨hm,hi⟩ := Classical.choose_spec exists_
    have e := List.inj_on_of_nodup_map ch.nodup hm hc hi
    simp [which,dite_eq_left exists_,e]
  have refs (i) (hi : i∈xs.map Cell.addr) : FingerTree.Code.read z.heap i 3=some (.ptr (which i)) := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hi
    rw [agree c hc];exact (pub_ c hc).2
  obtain ⟨u,splice,keys,after_,first,stop,ret,root,pred,payload,handles,fields,elsewhere⟩ := SlotSplice.program_runs
    (Store.base (K:=6) z) node pre post xs v which tree ch refs (fun i a b => new_ i a (residentRows _ b))
    (by simp [z,Store.base,Store.put,Function.update]) (by simp [z,Store.base,Store.put,Function.update])
    (by simp [z,Store.base,Store.put])
  have linked := SlotSplice.program.bank_runs (Store.extra (R:=10) (K:=6) z) splice
  rw [Store.extend_base] at linked
  have saved (c : Cell) (hc : c∈xs) : FingerTree.Code.read u.heap c.addr 3=some (.ptr (loc.locate c.point)) := by
    rw [←agree c hc];exact handles _ (List.mem_map_of_mem hc)
  have rhs (c : Cell) (hc : c∈xs) : Word.ptr c.addr≠ptr (headAddr post) := by
    cases eq : headAddr post with
    | none => simp [ptr]
    | some a =>
      intro same
      have where_ : c.addr=a := Word.ptr.inj (by simpa [ptr] using same)
      have member : a∈(pre++v::post).map Cell.addr := by rw [List.map_append,List.map_cons];exact List.mem_append_right _ (.tail _ (headAddr_mem eq))
      exact new_ _ (List.mem_map_of_mem hc) (where_ ▸ residentRows _ (.tail _ member))
  have links : Links u.heap 1 (xs.map Cell.addr) (ptr (headAddr post)) := by
    have all_ : Links u.heap 1 ((node::pre.map Cell.addr)++(xs.map Cell.addr++post.map Cell.addr)) .nil := by
      simpa using after_.forward
    simpa only [lastWord_head] using ((links_append ..).mp ((links_append ..).mp all_).2).1
  have span := span_of_links (d:=d) (live:=live) xs (fun c hc => ⟨_,c,after_,by simp [hc],rfl,rfl⟩) links rhs (fun c hc => by
      rw [←(pub_ c hc).1];exact (SourceSplice.Chain.hasPayload after_.cells (by simp [hc])).1)
    (fun c hc => by
      have marked := level.marked c.point (pts ▸ List.mem_map_of_mem hc)
      have liveBase : d.base c.point∈h.keys := by obtain ⟨_,lk,_⟩ := fetch marked;exact Finmap.mem_of_lookup_eq_some lk
      exact (fields _ 3 (by decide) (by decide) (by decide) (.inl (fun sh => new_ _ sh liveBase))).trans
        (SourceSplice.Extends.read ext marked))
  have stack_match (i) (hi : i∈h.keys) (f : Fin 9) (good : f=0 ∨ f=4 ∨ f=5) :
      FingerTree.Code.read u.heap i f=FingerTree.Code.read h i f := by
    have no : i∉xs.map Cell.addr := fun bad => new_ i bad hi
    have read_ : FingerTree.Code.read z.heap i f=FingerTree.Code.read h i f := by
      obtain ⟨r,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hi))
      simp [FingerTree.Code.read,lk,show z.heap.lookup i=some r from ext _ _ lk]
    rcases good with rfl|rfl|rfl <;> exact (fields _ _ (by decide) (by decide) (by decide) (.inl no)).trans read_
  obtain ⟨slots,ind,prepared⟩ := LocatorStack.prepare d xs L pts distinct level.lower
    (fun c hc => ⟨(pub_ c hc).1,SourceSplice.Chain.hasPayload after_.cells (by simp [hc])⟩)
    (fun c hc => new_ _ (List.mem_map_of_mem hc)) stack_match
  obtain ⟨k,vertical,cursor,right_,old_,node_,fr,above⟩ := LocatorStack.batch_runs u xs slots (ptr (headAddr post)) node
    ind prepared links rhs (by rw [first,nextAt_head]) stop root
  have vertical_ := LocatorStack.batch.bank_runs (Store.extra (R:=10) (K:=6) z) vertical
  have sizeU : u.size=m.size := congrArg Finset.card keys
  have len : xs.length=L.length := by simpa using congrArg List.length pts
  have pivot : HasPayload u.heap v := payload v (SourceSplice.Chain.hasPayload tree.cells (by simp))
  have away (q) (hq : q∈xs) : v.addr∉LocatorStack.region slots q := (prepared q hq).region_away pivot
    (SourceSplice.Chain.hasPayload after_.cells (by simp [hq]))
    (fun eq => absent (eq ▸ pts ▸ List.mem_map_of_mem hq))
  have detached : Detached d k.heap v.point v.addr := by
    refine ⟨?_,(fr.outside v.addr away 5).trans ((fields _ 5 (by decide) (by decide)
      (by decide) (.inr (by decide))).trans (SourceSplice.Extends.read ext level.bottom))⟩
    rw [←level.base];exact fr.payload pivot
  have private_ : node∉xs.map Cell.addr := fun bad => (List.nodup_cons.mp after_.unique).1
    (by simpa using (show node∈pre.map Cell.addr++xs.map Cell.addr++post.map Cell.addr from
      List.mem_append_left _ (List.mem_append_right _ bad)))
  have counter := (fr.owner node private_).trans ((fields _ 2 (by decide) (by decide) (by decide) (.inr (by decide))).trans
    (SourceSplice.Extends.read ext level.count))
  obtain ⟨j,counted,heap,hd,guard_,vret,nroot⟩ := HullCount.fixCount_runs k (xs.map Cell.addr) (ptr (headAddr post))
    node (pre.length+post.length) counter (links.copy fun i _ => fr.fields i 1 (by decide) (by decide) (by decide))
    (fun i hi => by obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi;exact rhs q hq) (by rw [cursor,first,nextAt_head]) right_ node_
  let n := j.extend (Store.extra (R:=10) (K:=6) z)
  obtain ⟨row,lk,_⟩ := fetch counter
  have edit : Preserves k.heap j.heap 2 := by rw [heap,setField,lk];exact Preserves.edit lk ..
  have counted_ := HullCount.fixCount.bank_runs (Store.extra (R:=10) (K:=6) z) counted
  have total := Routine.seq_runs 0 (spliceArgs.sound 0 args).1 (Routine.seq_runs 0 linked (Routine.seq_runs 0 vertical_ counted_))
  have th := fr.thread after_
  have final : Thread j.heap node (pre++xs++post) := ⟨th.forward.copy (fun _ _ => edit.2 _ 1 (by decide)),
    th.backward.copy (fun _ _ => edit.2 _ 8 (by decide)),th.unique,edit.chain (by decide) (by decide) (by decide) th.cells⟩
  have oldSlots (q) (hq : q∈xs) (i) (mem : i∈q.base::slots q.point) : i∈h.keys := by
    obtain ⟨ls,stk⟩ := level.lower q.point (pts ▸ List.mem_map_of_mem hq)
    rw [←(pub_ q hq).1] at stk
    have prior : Links u.heap 5 (q.base::ls) .nil :=
      stk.down.copy fun j hj => stack_match _ (JoinFork.stack_live stk _ hj) 5 (by decide)
    have eq := stack_eq (prepared q hq).stack.down prior
    rw [eq] at mem
    exact JoinFork.stack_live stk _ mem
  refine ⟨n,xs,slots,total.mono ?_ ?_,edit.1.symm.trans (fr.keys.trans keys),final,pts,hd.trans (cursor.trans first),fun c hc =>
    ⟨(pub_ c hc).1,(edit.2 _ 3 (by decide)).trans ((fr.fields _ 3 (by decide) (by decide) (by decide)).trans (saved c hc))⟩,
    ?_,guard_,vret.trans (old_.trans ret),nroot,(edit.2 _ 8 (by decide)).trans ((fr.fields _ 8 (by decide) (by decide) (by decide)).trans pred),
    ?_,detached.preserve edit (by decide) (by decide) (by decide),?_,firstHead,ch,⟨stored,state,kept,fresh⟩,?_,?_,?_,?_,?_,?_⟩
  · change 6+1+(19*xs.length+39+1+(32*xs.length+18+1+(5*(xs.map Cell.addr).length+12)))≤_
    simp only [List.length_map];omega
  · have sizeK : k.size=m.size := (congrArg Finset.card fr.keys).trans sizeU
    change max m.size (max m.size (max u.size k.size))≤_;simp [sizeU,sizeK]
  · change TombstoneFlush.Span j.heap d live node _ L (j.reg 0)
    rw [hd,cursor,first,←pts,←nextAt_head];exact TombstoneFlush.Span.preserve edit (by decide) (fr.span span)
  · change FingerTree.Code.read j.heap node 2=_
    simp [heap,setField,lk,FingerTree.Code.read,len]
  · intro c hc
    have stack := (above c hc).stack
    have ne : c.addr≠node := fun eq => private_ (eq ▸ List.mem_map_of_mem hc)
    exact ⟨⟨stack.down.copy (fun _ _ => edit.2 _ 5 (by decide)),stack.up.copy (fun _ _ => edit.2 _ 4 (by decide)),
      fun i hi => (edit.2 _ 0 (by decide)).trans (stack.bases _ hi),stack.unique⟩,by
      change FingerTree.Code.read j.heap c.addr 2=_
      rw [heap,SharedHandle.read_set_other _ _ _ _ _ _ (.inl ne)];exact (above c hc).owner⟩
  · intro c hc
    have after := fr.payload (payload c hc)
    obtain ⟨edge,data⟩ := after
    obtain ⟨base_,lk',x,y⟩ := data
    have xx : FingerTree.Code.read k.heap c.base 0=some (.scalar c.point.1) := by simp [FingerTree.Code.read,lk',x]
    have yy : FingerTree.Code.read k.heap c.base 1=some (.scalar c.point.2) := by simp [FingerTree.Code.read,lk',y]
    obtain ⟨row,found,vx⟩ := fetch ((edit.2 _ 0 (by decide)).trans xx)
    exact ⟨(edit.2 _ 0 (by decide)).trans edge,row,found,vx,
      by simpa [FingerTree.Code.read,found] using (edit.2 _ 1 (by decide)).trans yy⟩
  · intro i diff no
    change FingerTree.Code.read j.heap i 2=_
    rw [heap,SharedHandle.read_set_other _ _ _ _ _ _ (.inl diff)]
    exact (fr.owner i no).trans (fields _ 2 (by decide) (by decide) (by decide) (.inr (by decide)))
  · exact (edit.2 _ 3 (by decide)).trans ((fr.fields _ 3 (by decide) (by decide) (by decide)).trans
      (fields _ 3 (by decide) (by decide) (by decide) (.inl private_)))
  · intro outside
    have off (q) (hq : q∈xs) : node∉LocatorStack.region slots q := by
      obtain ⟨ls,stk,ne⟩ := outside q.point (pts ▸ List.mem_map_of_mem hq)
      rw [←(pub_ q hq).1] at stk ne
      have prior : Links u.heap 5 (q.base::ls) .nil :=
        stk.down.copy fun i hi => stack_match _ (JoinFork.stack_live stk _ hi) 5 (by decide)
      rw [←stack_eq (prepared q hq).stack.down prior] at ne
      exact fun mem => (List.mem_cons.mp mem).elim
        (fun eq => private_ (eq.symm ▸ List.mem_map_of_mem hq)) ne
    exact (edit.2 _ 4 (by decide)).trans ((fr.outside node off 4).trans
      (fields _ 4 (by decide) (by decide) (by decide) (.inl private_)))
  · intro i outside no f
    have older : i∉node::(pre++v::post).map Cell.addr := fun mem => outside (residentRows _ mem)
    have off (q) (hq : q∈xs) : i∉LocatorStack.region slots q := fun mem =>
      (List.mem_cons.mp mem).elim (fun eq => no (eq ▸ List.mem_map_of_mem hq))
        (fun hit => outside (oldSlots _ hq i hit))
    change FingerTree.Code.read j.heap i f=_
    have ne : i≠node := fun eq => older (List.mem_cons.mpr (.inl eq))
    rw [heap,SharedHandle.read_set_other _ _ _ _ _ _ (.inl ne)]
    exact (fr.outside i off f).trans (elsewhere i older no f)
  · intro i older fresh f
    have no : i∉xs.map Cell.addr := by
      rintro hi;obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi;exact fresh q hq List.mem_cons_self
    change FingerTree.Code.read j.heap i f=_
    have ne : i≠node := fun eq => older (List.mem_cons.mpr (.inl eq))
    rw [heap,SharedHandle.read_set_other _ _ _ _ _ _ (.inl ne)]
    exact (fr.outside i fresh f).trans (elsewhere i older no f)

end DCH.JoinDelete.Physical.ForkPath
