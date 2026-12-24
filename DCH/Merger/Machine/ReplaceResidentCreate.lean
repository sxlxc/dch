module

public import DCH.Merger.Machine.ReplaceRoomImage
public import DCH.Merger.Machine.ReplacePublicCreate

/-! The actual creation call builds the shared source table, allocates the
persistent bridge/equality rooms on both source threads, and publishes
neighbors and incoming links using its original output packet. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation SharedHandle.Alignment BridgeCode
open scoped Classical

def prepareRooms : Code := .seq (assign (.clear 5)) (set 19 0)
def residentCreate : Routine R F := .seq 5 (buildSources.bank 182) (.seq 5 (prepareRooms.code 5) (.seq 5 Rooms.both initPublic))

structure ResidentPacket (out : Mem) (h : Storage) (I : Inputs) (A B : List Cell)
    (loc : Point→ℕ) (room : Point→Bool→ℕ) (ids : List ℕ) : Prop where
  allocated : Publish.Allocated h out.heap ids
  packet : Nodes (interface residentCreate) out.heap (out.reg 2) ids (I.visible.map loc)
  image : EntryImage h I loc (fun d => if d then B else A)
  rooms : Rooms.EmptyIndex h loc A B room
  table : Rooms.PrivateTable h I loc A B room
  hidden : ∀q∈I.points,q∉I.visible → read h (loc q) 5=some .nil

set_option maxRecDepth 8000 in
theorem resident_packet (m : Memory) (extra : Fin 182 → Word) (I : Inputs) (legal : I.Legal)
    (A B : List Cell) (lhs : m.regs 0=head A) (rhs : m.regs 1=head B)
    (a : Chain m.heap 1 A) (b : Chain m.heap 1 B) (nd : (addresses A B).Nodup)
    (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right) :
    let s := (⟨m.regs,m.heap⟩ : Store 10 9).extend extra
    ∃ (out : Mem) (h : Storage) (loc : Point→ℕ) (room : Point→Bool→ℕ) (ids : List ℕ),
      residentCreate.Runs s out (134*(A.length+B.length)+117+initCost I.visible.length) (m.heap.keys.card+4*(A.length+B.length)+3) ∧
      ResidentPacket out h I A B loc room ids ∧ h.keys.card≤m.heap.keys.card+A.length+B.length+3+2*(Rooms.selectedCells A B).length := by
  let s := (⟨m.regs,m.heap⟩ : Store 10 9).extend extra
  obtain ⟨mid,base,dir,l,r,es,ids,first,state,root,al,packet,space,hidden⟩ :=
    source_packet_clean m extra I legal A B lhs rhs a b nd pa pb
  let loc := locate es
  let u := (mid.put 5 .nil).put 19 (.scalar 0)
  have prep : prepareRooms.exec mid=some u := rfl
  obtain ⟨t,rs,scan,installed,names,keep⟩ := Rooms.both_runs state u al root rfl rfl
  have live (q : Point) (mem : q∈(A++B).map Cell.point) : loc q∈base.heap.keys := by
    obtain ⟨_,v⟩ := (state.indexed.refs q mem).1;exact Retained.read_live v.primary
  have seen (q : Point) (hq : q∈I.visible) : q∈(A++B).map Cell.point := by
    have un := upperVertices_subset _ (mem_upperChain.mp hq);simpa [Inputs.points,←pa,←pb] using un
  have old (pair) (hm : pair∈rs) : pair.handle∈base.heap.keys := by
    obtain ⟨c,hc,id⟩ := List.mem_map.mp (names ▸ List.mem_map_of_mem (f:=Rooms.Pair.handle) hm)
    exact id ▸ live _ ((Rooms.selected_coordinates A B _).mp (List.mem_map_of_mem hc))
  obtain ⟨base',inst,owned,packetRows⟩ := installed.mirror al old
  have ready := inst.ready state
  obtain ⟨room,index,private_⟩ := Rooms.installed_index state inst names
  have packet' := nodes_same create packet packetRows
  have pub := keep 2 (by unfold Rooms.temporary;decide)
  have packetT : Nodes (interface residentCreate) t.heap (t.reg 2) ids (I.visible.map loc) := by
    rw [pub];exact nodes_port packet'
  have vis : I.visible.Nodup := (upperChain_increasing I.points).imp (fun lt e => lt.ne (congrArg Prod.fst e))
  have distinct : (I.visible.map loc).Nodup := vis.map_on
    (fun x hx y hy => state.indexed.uniqueHandle x (seen x hx) y (seen y hy))
  obtain ⟨out,init,reclaim,results,dbl,inc,marks⟩ := initialize_packet I loc t base' owned packetT (ready_members ready) distinct
    (fun q h => inst.extends (live q (seen q h)))
  have all := Routine.seq_runs 5 first (Routine.seq_runs 5 (prepareRooms.sound 5 prep).1 (Routine.seq_runs 5 scan init))
  let h := publicFields base' I loc
  have off (q) (hq : q∈(A++B).map Cell.point) (d) : room q d∉I.visible.map loc := by
    rintro hit;obtain ⟨p,hp,id⟩ := List.mem_map.mp hit;exact private_ q hq d (id ▸ live p (seen p hp))
  have index' : Rooms.EmptyIndex h loc A B room := by
    refine ⟨?_,?_,?_,index.unique⟩
    · intro p hp
      have x := index.slots p hp
      exact ⟨(public_frame _ _ _ _ 7 (.inr (by decide))).trans x.first,
        (public_frame _ _ _ _ 3 (.inl (off p hp true))).trans x.second,
        fun d hz => (public_frame _ _ _ _ 0 (.inl (off p hp d))).trans (x.empty d hz),fun _ _ hz => by contradiction⟩
    · exact fun p hp f ne => (public_frame _ _ _ _ f (.inl (off p hp true))).trans (index.fields p hp f ne)
    · exact fun p hp f hf => (public_frame _ _ _ _ f (.inl (off p hp false))).trans (index.incoming p hp f hf)
  have size := inst.size
  have cardinal : rs.length=(Rooms.selectedCells A B).length := by simpa only [List.length_map] using congrArg List.length names
  have endSize := first.output_size
  have finalSize := scan.output_size
  have limited := Rooms.selected_length A B
  refine ⟨out,h,loc,room,ids,all.mono ?_ ?_,⟨reclaim,results,⟨sources_initialized ready,dbl,inc,dir,l,r,es,_,ready_initialized ready marks,fun _ _ => rfl⟩,
    index',⟨dir,l,r,es,_,ready_initialized ready marks,fun _ _ => rfl,fun q hq g mem => private_ q hq g (Rooms.footprint_live state mem)⟩,?_⟩,?_⟩
  · change 112*(A.length+B.length)+94+1+(3+1+(22*(A.length+B.length)+17+1+initCost I.visible.length))≤_;omega
  · change max (m.heap.keys.card+2*(A.length+B.length)+3) (max mid.size (max (mid.size+2*(A.length+B.length)) t.size))≤_
    change t.size≤mid.size+2*(A.length+B.length) at finalSize
    omega
  · intro q hq unseen
    have owner : q∈(A++B).map Cell.point := by simpa [Inputs.points,←pa,←pb] using hq
    have away : loc q∉I.visible.map loc := by
      intro hit;obtain ⟨x,vis,eq⟩ := List.mem_map.mp hit;exact unseen ((state.indexed.uniqueHandle x (seen x vis) q owner eq) ▸ vis)
    exact (public_frame _ _ _ _ 5 (.inl away)).trans (inst.copy_read (by decide) (hidden q hq unseen))
  · change (publicFields base' I loc).keys.card≤_
    simp only [publicFields,edits_keys]
    omega

set_option maxRecDepth 8000 in
theorem resident_create (m : Memory) (extra : Fin 182 → Word) (I : Inputs) (legal : I.Legal)
    (A B : List Cell) (lhs : m.regs 0=head A) (rhs : m.regs 1=head B)
    (a : Chain m.heap 1 A) (b : Chain m.heap 1 B) (nd : (addresses A B).Nodup)
    (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right) :
    let s := (⟨m.regs,m.heap⟩ : Store 10 9).extend extra
    ∃ (res : CallResult (interface residentCreate).machine.State) (loc : Point → ℕ) (room : Point→Bool→ℕ),
      (interface residentCreate).evaluates (residentCreate.state residentCreate.first s) res ∧
      EntryImage res.state.heap I loc (fun d => if d then B else A) ∧ Rooms.EmptyIndex res.state.heap loc A B room ∧
      Rooms.PrivateTable res.state.heap I loc A B room ∧
      res.output=I.visible.map loc ∧
      res.time≤134*(A.length+B.length)+117+initCost I.visible.length ∧
      res.peak≤m.heap.keys.card+4*(A.length+B.length)+3 ∧
      res.state.heap.keys.card≤m.heap.keys.card+A.length+B.length+3+2*(Rooms.selectedCells A B).length := by
  obtain ⟨out,h,loc,room,ids,run,packet,space⟩ := resident_packet m extra I legal A B lhs rhs a b nd pa pb
  obtain ⟨pc,halt,walk⟩ := run
  obtain ⟨full,steps,high⟩ := walk.call halt
  let res : CallResult (interface residentCreate).machine.State :=
    ⟨{residentCreate.state pc out with heap:=h},I.visible.map loc,full.time,full.space⟩
  refine ⟨res,loc,room,?_,packet.image,packet.rooms,packet.table,rfl,steps,high,space⟩
  exact ⟨_,full,⟨ids,packet.packet,packet.allocated.nodup,by
    exact congrArg (fun (k : Storage) => ({residentCreate.state pc out with heap:=k} : (interface residentCreate).machine.State)) packet.allocated.erase.symm⟩,rfl,rfl⟩

end DCH.Merger.Physical.PaperReplace
