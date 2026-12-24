module

public import DCH.Merger.Machine.ReplaceSourceStorage

/-! Exchange the deleted pivot's two private rooms and its public records
for the packet's new rooms. The routine uses the saved pivot, packet head
and right neighbor. Reclamation precedes the bounded allocation traversal. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture
open scoped Classical

def exchangeRooms (d : Bool) : Routine R F := .seq 5 (Rooms.retireRooms d) Rooms.newRooms

variable {was : Storage} {t u : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}

structure RoomExchange (post : SplicePost was t I d p L dir l r A B es xs slots) (room : Point→Bool→ℕ) (u : Mem) where
  middle : Mem
  rows : List Rooms.Pair
  erased : middle.heap=eraseAll t.heap [post.guards.old.addr,post.guards.old.base,post.loc p,room p false,room p true]
  fresh : Rooms.Installed middle.heap u.heap rows
  handles : rows.map Rooms.Pair.handle=xs.map (fun c => post.loc c.point)
  blank : ∀z∈rows,z.Empty u.heap
  resident : ∀i∈activeRows dir l r (post.chain false) (post.chain true) post.loc,i∈middle.heap.keys
  active : ∀i∈activeRows dir l r (post.chain false) (post.chain true) post.loc,∀f : Fin 9,f≠7 → read u.heap i f=read t.heap i f
  ports : ∀i : Reg,i∈[1,2,3,5,16,17,19] → u.reg i=t.reg i
  size : u.size+5=t.size+2*L.length

theorem SplicePost.exchange (post : SplicePost was t I d p L dir l r A B es xs slots) (legal : LegalReplace I d p L)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es)
    (atlas : Atlas I (fun g => cells g A B)) {room : Point→Bool→ℕ} (arcs : atlas.Stored was (locate es) room)
    (separate : room p true≠room p false)
    (prev : ∀q∈(A++B).map Cell.point,∀f,room q f∉footprint dir l r A B es) :
    ∃ u,(exchangeRooms d).Runs t u (22*L.length+25) (t.size+2*L.length) ∧ Nonempty (RoomExchange post room u) := by
  have gm : post.guards.old∈cells d A B := (congrArg (fun cs => post.guards.old∈cs) post.guards.source).mpr (List.mem_append_right _ List.mem_cons_self)
  have pm : p∈(A++B).map Cell.point := post.guards.point ▸ List.mem_map_of_mem (f:=Cell.point) (Retained.side_in gm)
  have before : Slots was (locate es p) (room p) (atlas.data p) := post.guards.point ▸ arcs.slots d post.guards.old gm
  obtain ⟨v,free,cs,heap,ports⟩ := post.retire legal old before separate (prev p pm)
  let used := activeRows dir l r (post.chain false) (post.chain true) post.loc
  have off := post.released_rows old atlas arcs prev
  have copy (i) (hi : i∈used) (f) : read v.heap i f=read t.heap i f := by simp [heap,FingerTree.Code.read,eraseAll_lookup,off i hi]
  obtain ⟨m,initial,st⟩ := post.staged
  have frame := SourceFrame.of_rows (h:=t.heap) (k:=v.heap) (fun i hi f _ => copy i hi f)
  have changed := SourceFrame.staged st (initial ▸ frame)
  have held (i : Reg) (hi : i∈[5,8,19,29]) := ports i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;rcases hi with rfl|rfl|rfl|rfl <;> decide)
  obtain ⟨u,rs,walk,formed,ids,sz,empty,kept⟩ := Rooms.allocate_after post v held ⟨_,rfl,changed⟩
  have live := staged_rows_live changed
  have trace := Routine.seq_runs 5 free walk
  refine ⟨u,trace.mono (by omega) (by omega),⟨v,rs,heap,formed,ids,empty,live,?_,?_,by omega⟩⟩
  · intro i hi f hf;exact (formed.read_old (live i hi) f (.inr hf)).trans (copy i hi f)
  · intro i hi;exact (kept i (by unfold Rooms.temporary;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (ports i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))

theorem SplicePost.outside_visible (post : SplicePost was t I d p L dir l r A B es xs slots) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) {q} (hq : q∈post.guards.left++post.guards.right) :
    q∈(I.replace d p L).visible := by
  have partition := JoinDelete.chain_splice gone legal.union_shrinks
    (fun a ha ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp ha)) ne) post.guards.publicCut
  change q∈UpperChain (I.replace d p L).points
  rw [partition]
  exact (List.mem_append.mp hq).elim (fun h => List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)

theorem RoomExchange.finish {post : SplicePost was t I d p L dir l r A B es xs slots} {room}
    (ex : RoomExchange post room u) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (shown : Doubly was (I.visible.map post.loc))
    (before : Incoming t.heap (I.replace d p L) post.loc) :
    let J := I.replace d p L
    let out := I.report J
    ∃ res : CallResult (interface reportProgram).machine.State,
      (interface reportProgram).evaluates (reportProgram.state reportProgram.first u) res ∧
      res.output=out.map post.loc ∧ EntryImage res.state.heap J post.loc post.chain ∧
      res.time≤reportCost 0+out.length*(emitCost+2+(rowStep.cost+2)) ∧ res.peak≤u.size+out.length ∧
      res.state.heap.keys=u.heap.keys ∧ (∀i,read res.state.heap i 0=read u.heap i 0) ∧
      res.state.heap=applyEdits u.heap (stitch (post.guards.left.getLast?.map post.loc) (post.guards.right.head?.map post.loc) (out.map post.loc)) ∧
      ∃ regs : Fin 10→Word,Indexed ⟨regs,res.state.heap⟩ J dir l r (post.chain false) (post.chain true) post.loc := by
  obtain ⟨_,_,s⟩ := post.staged
  have active q (hq : q∈(I.replace d p L).visible) : post.loc q∈activeRows dir l r (post.chain false) (post.chain true) post.loc := active_cases.mpr (Or.inr (Or.inr (Or.inr (List.mem_map_of_mem (f:=post.loc) (s.mem_visible hq)))))
  apply post.finish legal gone shown u (SourceFrame.of_rows ex.active) ex.ports
  · intro q hq f hf;exact ex.active _ (active q (post.outside_visible legal gone hq)) _ (by rcases hf with rfl|rfl <;> decide)
  · intro q hq
    obtain ⟨b,rd,geom⟩ := before q hq
    exact ⟨b,(ex.active _ (active q hq) 5 (by decide)).trans rd,geom⟩

end DCH.Merger.Physical.PaperReplace
