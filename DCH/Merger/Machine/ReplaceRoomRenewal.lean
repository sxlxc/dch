module

public import DCH.Merger.Machine.ReplaceRoomExchange

/-! Rebuild the private room index by changing only the assignments for
new packet handles. The unchanged assignments denote the same addresses.
The table and the two room writes come from the bounded exchange routine. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture Rooms
open scoped Classical

theorem footprint_in_active {m I dir l r A B es loc} (rd : Ready m I dir l r A B es)
    (agree : ∀q∈(A++B).map Cell.point,locate es q=loc q) {i} (hi : i∈footprint dir l r A B es) :
    i∈activeRows dir l r A B loc := by
  apply active_cases.mpr
  simp only [footprint,List.mem_cons,List.mem_append] at hi
  rcases hi with h|h|h|(h|h)|h
  · exact .inl (by simp [h])
  · exact .inl (by simp [h])
  · exact .inl (by simp [h])
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · obtain ⟨e,me,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,v⟩ := (rd.refs e me).1
    obtain ⟨g,c,owner,_⟩ := v.owned
    have member : c∈cells g A B := by change c∈(if g then B else A);rw [←rd.side g];exact List.mem_filterMap.mpr ⟨e,me,owner⟩
    have pt := (v.rows g c owner).1
    have key : e.group.primary.point∈(A++B).map Cell.point := pt ▸ List.mem_map_of_mem (f:=Cell.point) (Retained.side_in member)
    exact .inr (.inr (.inr (List.mem_map.mpr ⟨_,key,(agree _ key).symm.trans (locate_mem rd.points me)⟩)))

variable {was : Storage} {t u : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
variable {post : SplicePost was t I d p L dir l r A B es xs slots} {room : Point→Bool→ℕ}

theorem RoomExchange.keep_room (ex : RoomExchange post room u)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es)
    (legal : LegalReplace I d p L) (idx : EmptyIndex was (locate es) A B room)
    (priv : ∀q∈(A++B).map Cell.point,∀f,room q f∉footprint dir l r A B es)
    {q : Point} (hq : q∈(A++B).map Cell.point) (ne : q≠p) (f : Bool) :
    room q f∈ex.middle.heap.keys ∧ ∀j w,read was (room q f) j=some w → read u.heap (room q f) j=some w := by
  let cell := post.guards.old
  have gm : cell∈cells d A B := (congrArg (fun cs => cell∈cs) post.guards.source).mpr (List.mem_append_right _ List.mem_cons_self)
  have cm := Retained.side_in gm
  have pm : p∈(A++B).map Cell.point := post.guards.point ▸ List.mem_map_of_mem (f:=Cell.point) cm
  obtain ⟨e,me,_,addr⟩ := old.item pm
  have stay : room q f∉[cell.addr,cell.base,post.loc p,room p false,room p true] := by
    have outside := priv q hq f
    rw [post.stable p legal.exposed,←addr]
    simp only [footprint,List.mem_cons,List.mem_append,not_or] at outside
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    refine ⟨fun eq => outside.2.2.2.1.1 (eq ▸ List.mem_map_of_mem (f:=Cell.addr) cm),
      fun eq => outside.2.2.2.1.2 (eq ▸ List.mem_map_of_mem (f:=Cell.base) cm),
      fun eq => outside.2.2.2.2 (eq ▸ List.mem_map_of_mem (f:=Item.addr) me),
      fun eq => ne (idx.unique q hq p pm f false eq).1,fun eq => ne (idx.unique q hq p pm f true eq).1⟩
  have same (j) : read ex.middle.heap (room q f) j=read t.heap (room q f) j := by
    change room q f∉[post.guards.old.addr,post.guards.old.base,post.loc p,room p false,room p true] at stay
    simp only [ex.erased,FingerTree.Code.read,eraseAll_lookup,stay,ite_false]
  have rd := (idx.slots q hq).empty f rfl
  have live := Retained.read_live ((same 0).trans (post.privateRows _ (priv q hq f) 0 _ rd))
  have away : room q f∉ex.rows.map Pair.handle := by
    rw [ex.handles]
    rintro hit
    obtain ⟨c,mem,eq⟩ := List.mem_map.mp hit
    exact (post.freshHandles c mem).1 (eq ▸ Retained.read_live rd)
  exact ⟨live,fun j w read_ => (ex.fresh.read_old live j (.inl away)).trans ((same j).trans (post.privateRows _ (priv q hq f) j w read_))⟩

theorem RoomExchange.renew (ex : RoomExchange post room u) (legal : LegalReplace I d p L) (gone : p∉(I.replace d p L).points)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es)
    (atlas : Atlas I (fun g => cells g A B)) (arcs : atlas.Stored was (locate es) room)
    (idx : EmptyIndex was (locate es) A B room)
    (priv : ∀q∈(A++B).map Cell.point,∀f,room q f∉footprint dir l r A B es) :
    ∃ room',EmptyIndex u.heap post.loc (post.chain false) (post.chain true) room' ∧
      ∀q∈((post.chain false++post.chain true).map Cell.point),∀f,room' q f∉activeRows dir l r (post.chain false) (post.chain true) post.loc := by
  let coords := (post.chain false++post.chain true).map Cell.point
  let former := (A++B).map Cell.point
  let used := activeRows dir l r (post.chain false) (post.chain true) post.loc
  obtain ⟨m,_,s⟩ := post.staged
  have member (q) (hq : q∈coords) : q∈(I.replace d p L).points := by
    rw [Inputs.points,←s.left,←s.right,←List.toFinset_append,←List.map_append];exact List.mem_toFinset.mpr hq
  have active (q) (hq : q∈coords) : post.loc q∈used := active_cases.mpr (.inr (.inr (.inr (List.mem_map_of_mem hq))))
  have choose (q) (hq : q∈coords) (new_ : q∉former) : ∃z∈ex.rows,z.handle=post.loc q := by
    obtain ⟨c,hc,id⟩ := List.mem_map.mp hq
    obtain ⟨g,hg⟩ : ∃g,c∈post.chain g := (List.mem_append.mp hc).elim (fun m => ⟨false,m⟩) (fun m => ⟨true,m⟩)
    have f := (post.old_or_packet hg).resolve_left (fun old_ => new_ (id ▸ List.mem_map_of_mem (f:=Cell.point) old_))
    apply List.mem_map.mp
    rw [ex.handles,←id];exact List.mem_map_of_mem (f:=fun c => post.loc c.point) f
  let key (q) := if h : q∈coords ∧ q∉former then (choose q h.1 h.2).choose else (⟨0,0,0⟩ : Pair)
  have picked (q) (hq : q∈coords) (hn : q∉former) : key q∈ex.rows ∧ (key q).handle=post.loc q := by
    simpa [key,hq,hn] using (choose q hq hn).choose_spec
  let named (q : Point) (g : Bool) := if q∈former then room q g else (key q).room g
  have newAddr (q) (hq : q∈coords) (hn : q∉former) (f) : (key q).room f∉ex.middle.heap.keys := by
    apply ex.fresh.fresh_rows.2;apply List.mem_flatMap.mpr;refine ⟨_,(picked q hq hn).1,?_⟩
    cases f <;> simp [Pair.room,Pair.addrs]
  have keep (q) (hq : q∈coords) (ho : q∈former) := ex.keep_room old legal idx priv ho (fun eq => gone (eq ▸ member q hq))
  have oldSlots (q) (hq : q∈coords) (ho : q∈former) : Slots u.heap (post.loc q) (room q) (fun _ => none) := by
    let sl := idx.slots q ho
    have prior := post.allHandles q ho
    have t7 := (prior.2 7).trans sl.first
    have no : post.loc q∉ex.rows.map Pair.handle := by
      rw [ex.handles];rintro hit;obtain ⟨c,mem,id⟩ := List.mem_map.mp hit
      exact (post.freshHandles c mem).1 ((id.trans prior.1) ▸ Retained.read_live sl.first)
    have mids : read ex.middle.heap (post.loc q) 7=some (.ptr (room q true)) := by
      have live := ex.resident _ (active q hq)
      rw [ex.erased,eraseAll_keys,Finset.mem_sdiff,List.mem_toFinset] at live
      rw [ex.erased];simpa [FingerTree.Code.read,eraseAll_lookup,live.2] using t7
    exact ⟨(ex.fresh.read_old (ex.resident _ (active q hq)) 7 (.inl no)).trans mids,
      (keep q hq ho true).2 _ _ sl.second,fun f _ => (keep q hq ho f).2 _ _ (sl.empty f rfl),fun _ _ h => by contradiction⟩
  refine ⟨named,⟨?_,?_,?_,?_⟩,?_⟩
  · intro q hq
    by_cases ho : q∈former
    · simpa [named,ho] using oldSlots q hq ho
    · simpa [named,ho,←(picked q hq ho).2] using (ex.blank _ (picked q hq ho).1).slots
  · intro q hq f hf
    by_cases ho : q∈former
    · simpa [named,ho] using (keep q hq ho true).2 _ _ (idx.fields q ho f hf)
    · simpa [named,ho,Pair.room] using (ex.blank _ (picked q hq ho).1).blank f hf
  · intro q hq f hf
    by_cases ho : q∈former
    · simpa [named,ho] using (keep q hq ho false).2 _ _ (idx.incoming q ho f hf)
    · simpa [named,ho,Pair.room] using (ex.blank _ (picked q hq ho).1).incoming f hf
  · intro q hq z hz f g eq
    by_cases qo : q∈former <;> by_cases zo : z∈former <;> simp only [named,qo,zo,ite_true,ite_false] at eq
    · exact idx.unique q qo z zo f g eq
    · exact (newAddr z hz zo g (eq ▸ (keep q hq qo f).1)).elim
    · exact (newAddr q hq qo f (eq ▸ (keep z hz zo g).1)).elim
    · obtain ⟨same,fg⟩ := ex.fresh.distinct (picked q hq qo).1 (picked z hz zo).1 f g eq
      exact ⟨s.unique _ hq _ hz ((picked q hq qo).2.symm.trans (same ▸ (picked z hz zo).2)),fg⟩
  · intro q hq f
    by_cases ho : q∈former
    · simpa [named,ho] using post.rooms_private old atlas arcs priv q ho f
    · simpa [named,ho] using fun m => newAddr q hq ho f (ex.resident _ m)

end DCH.Merger.Physical.PaperReplace
