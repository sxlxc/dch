module

public import DCH.JoinDelete.SlotSplice
public import DCH.JoinDelete.ForkVertical
public import DCH.JoinDelete.HullCount
import Mathlib.Tactic

/-! Consume a fork's raw merger return in the same physical heap.
The caller-owned packet is spliced in place, and the tombstone loop
receives the resulting guarded interval. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Local Mem Code)
open scoped Classical

def spliceArgs : Code := ops [.assignment (.copy 0 1),.assignment (.copy 2 0),.read 2 2 9]
def publish : Routine 16 9 := .seq 0 (spliceArgs.code 0) (.seq 0 (SlotSplice.program.bank 6) (.seq 0 (LocatorStack.batch.bank 6) (HullCount.fixCount.bank 6)))

theorem span_of_links {h d live node stop} (xs : List Cell) (here : ∀ c∈xs,TombstoneFlush.Occurs h node c.point c.addr) (xs_ : Links h 1 (xs.map Cell.addr) stop)
    (away : ∀ c∈xs,Word.ptr c.addr≠stop) (data : ∀ c∈xs,FingerTree.Code.read h c.addr 0=some (.ptr (d.base c.point)))
    (alive : ∀ c∈xs,FingerTree.Code.read h (d.base c.point) 3=some (flag (d.base c.point) (!live c.point))) :
    TombstoneFlush.Span h d live node stop (xs.map Cell.point) (nextAt (xs.map Cell.addr) stop) := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    exact ⟨c.addr,nextAt (xs.map Cell.addr) stop,rfl,away c List.mem_cons_self,data c List.mem_cons_self,xs_.1,
      alive c List.mem_cons_self,here c List.mem_cons_self,ih (fun q hq => here q (.tail _ hq)) xs_.2 (fun v hv => away v (.tail _ hv))
        (fun v hv => data v (.tail _ hv)) (fun v hv => alive v (.tail _ hv))⟩

/-- The resident level data needed by the publication step. It belongs
to the retained heap in the public merger's transfer contract. -/
structure LevelFrame (h : Storage) (d : Directory) (live : Point→Bool) (L : List Point) (node : ℕ)
    (pre post : List Cell) (v : Cell) : Prop where
  thread : Thread h node (pre++v::post)
  owner : FingerTree.Code.read h v.addr 2=some (.ptr node)
  base : v.base=d.base v.point
  bottom : FingerTree.Code.read h v.addr 5=some .nil
  count : FingerTree.Code.read h node 2=some (.scalar (pre.length+post.length+1 : ℕ))
  lower : ∀ p∈L,∃ slots,LocatorStack.Stack h (d.base p) slots
  marked : ∀ p∈L,FingerTree.Code.read h (d.base p) 3=some (flag (d.base p) (!live p))

theorem publish_runs {resident : Storage→Prop} {d : Directory} {live loc} (m : Mem) (L : List Point)
    (node : ℕ) (pre post : List Cell) (v : Cell) (slot : m.reg 2=.ptr v.addr)
    (distinct : L.Nodup) (absent : v.point∉L) (return_ : Transfer d m.heap L (m.reg 0) loc resident)
    (frameOf : ∀ h,resident h → LevelFrame h d live L node pre post v) :
    ∃ (n : Mem) (xs : List Cell) (slots : Point→List ℕ), publish.Runs m n (56*L.length+78) m.size ∧ n.heap.keys=m.heap.keys ∧
      Thread n.heap node (pre++xs++post) ∧ xs.map Cell.point=L ∧ n.reg 0=firstWord xs (headAddr post) ∧
      (∀ c∈xs,c.base=d.base c.point ∧ FingerTree.Code.read n.heap c.addr 3=some (.ptr (loc.locate c.point))) ∧
      TombstoneFlush.Span n.heap d live node (ptr (headAddr post)) L (n.reg 0) ∧
      n.reg 3=ptr (headAddr post) ∧ n.reg 6=.ptr v.addr ∧ n.reg 9=.ptr node ∧
      FingerTree.Code.read n.heap v.addr 8=some (ptr (lastAddr pre)) ∧
      FingerTree.Code.read n.heap node 2=some (.scalar (pre.length+post.length+L.length : ℕ)) ∧
    Detached d n.heap v.point v.addr ∧ (∀ c∈xs,LocatorStack.After n.heap slots node c) ∧
    (∀ i,i∉node::(pre++v::post).map Cell.addr → (∀ c∈xs,i∉LocatorStack.region slots c) → ∀ f,
        FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f) := by
  obtain ⟨h,xs,state,ext,hd,ch,pts,pub_,new_⟩ := return_.contents
  have level := frameOf h state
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
  obtain ⟨slots,ind,prepared⟩ := LocatorStack.prepare d xs L pts distinct level.lower
    (fun c hc => ⟨(pub_ c hc).1,SourceSplice.Chain.hasPayload after_.cells (by simp [hc])⟩)
    (fun c hc => new_ _ (List.mem_map_of_mem hc)) (fun i hi f good => by
      have no : i∉xs.map Cell.addr := fun bad => new_ i bad hi
      have read_ : FingerTree.Code.read z.heap i f=FingerTree.Code.read h i f := by
        obtain ⟨r,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hi))
        simp [FingerTree.Code.read,lk,show z.heap.lookup i=some r from ext _ _ lk]
      rcases good with rfl|rfl|rfl <;> exact (fields _ _ (by decide) (by decide) (by decide) (.inl no)).trans read_)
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
  refine ⟨n,xs,slots,total.mono ?_ ?_,edit.1.symm.trans (fr.keys.trans keys),final,pts,hd.trans (cursor.trans first),fun c hc =>
    ⟨(pub_ c hc).1,(edit.2 _ 3 (by decide)).trans ((fr.fields _ 3 (by decide) (by decide) (by decide)).trans (saved c hc))⟩,
    ?_,guard_,vret.trans (old_.trans ret),nroot,(edit.2 _ 8 (by decide)).trans ((fr.fields _ 8 (by decide) (by decide) (by decide)).trans pred),
    ?_,detached.preserve edit (by decide) (by decide) (by decide),?_,?_⟩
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
  · intro i older fresh f
    have no : i∉xs.map Cell.addr := by
      rintro hi;obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi;exact fresh q hq List.mem_cons_self
    change FingerTree.Code.read j.heap i f=_
    have ne : i≠node := fun eq => older (List.mem_cons.mpr (.inl eq))
    rw [heap,SharedHandle.read_set_other _ _ _ _ _ _ (.inl ne)]
    exact (fr.outside i fresh f).trans (elsewhere i older no f)

end DCH.JoinDelete.Physical.ForkPath
