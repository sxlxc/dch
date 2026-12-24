module

public import DCH.Merger.Machine.ReplaceGapCall
public import DCH.Merger.Machine.ReplaceGapPersist
public import DCH.Merger.Machine.ReplacePrivateReturn

/-! Permanent room contents on the returned heap. Stitching the public
report and reclaiming the pivot and bypasses preserve both slots, all
source backlinks, and the auxiliary equality fields for the next call. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch Rooms
open scoped Classical

variable {was h : Storage} {t : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L dir l r A B es xs slots} {prior : Point→Bool→ℕ} {raw : Bool→Option Data}
local notation "J" => I.replace d p L
local notation "coords" => List.map Cell.point (post.chain false++post.chain true)
local notation "used" => activeRows dir l r (post.chain false) (post.chain true) post.loc

theorem SplicePost.coord_mem (post : SplicePost was t I d p L dir l r A B es xs slots) {g c} (m : c∈post.chain g) :
    c.point∈(post.chain false++post.chain true).map Cell.point := List.mem_map_of_mem (f:=Cell.point) (by cases g <;> first | exact List.mem_append_left _ m | exact List.mem_append_right _ m)

theorem GapReturn.raw_room (ret : GapReturn post raw prior h) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    {q} (mq : q∈coords) (g : Bool) (f : Fin 9) : read h (ret.room q g) f=read ret.searched (ret.room q g) f := by
  let i := ret.room q g
  have off : i∉bankIds post.bank := by
    intro m;simp only [bankIds,sideIds,List.mem_append] at m
    rcases m with (m|m)|(m|m) <;> exact ret.entry.bankPrivate _ _ _ m q mq g rfl
  have held : i∉post.retiredRows prior := ret.safe q mq g
  let bef := post.guards.left
  let aft := post.guards.right
  let fresh := I.report (J)
  have chain : (J).visible=bef++fresh++aft :=
    JoinDelete.chain_splice gone legal.union_shrinks (fun a ha ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp ha)) ne) post.guards.publicCut
  have no (z) (m : z∈(J).visible) : post.loc z≠i := by
    have member : post.loc z∈used := active_cases.mpr (.inr (.inr (.inr (List.mem_map_of_mem (f:=post.loc) (post.coord_of_vertex (mem_upperChain.mp m))))))
    exact fun eq => ret.entry.private_ q mq g (show i∈used from eq ▸ member)
  have body : i∉fresh.map post.loc := by
    rintro hit;obtain ⟨z,m,eq⟩ := List.mem_map.mp hit;exact no z (chain ▸ List.mem_append_left _ (List.mem_append_right _ m)) eq
  have left : i∉(bef.getLast?.map post.loc).toList := by
    rintro hit;obtain ⟨z,m,eq⟩ := Option.mem_map.mp (Option.mem_toList.mp hit)
    exact no z (chain ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getLast? m))) eq
  have right : i∉(aft.head?.map post.loc).toList := by
    rintro hit;obtain ⟨z,m,eq⟩ := Option.mem_map.mp (Option.mem_toList.mp hit)
    exact no z (chain ▸ List.mem_append_right _ (List.mem_of_head? m)) eq
  apply (congrArg (fun heap => read heap i f) ret.stitched).trans
  refine (stitch_frame _ _ _ _ _ f (fun _ hit => (List.mem_append.mp hit).elim body right)
    (fun _ hit => (List.mem_append.mp hit).elim left body) (fun _ => body)).trans ?_
  simp only [ret.publicHeap,FingerTree.Code.read,eraseAll_lookup,off,held,ite_false]
  rfl

theorem GapReturn.resident (ret : GapReturn post raw prior h) (legal : LegalReplace I d p L) (gone : p∉(J).points) :
    (∀g,∀c∈post.chain g,Room h post.loc ret.room c.point) ∧
    (∀g,∀c∈post.chain g,read h c.addr 2=some (.ptr (post.loc c.point))) ∧
    PrivateTable h (J) post.loc (post.chain false) (post.chain true) ret.room := by
  obtain ⟨regs,s⟩ := ret.indexed
  obtain ⟨items,old,agree⟩ := s.table
  have coords_ (g) (c) (m : c∈post.chain g) : c∈cells g (post.chain false) (post.chain true) := by cases g <;> exact m
  have keys : h.keys=(ret.searched.keys \ (bankIds post.bank).toFinset) \ (post.retiredRows prior).toFinset := by
    apply (congrArg Finmap.keys ret.stitched).trans
    rw [edits_keys,ret.publicHeap,eraseAll_keys,eraseAll_keys]
  have searchKeys : ret.searched.keys=ret.prepared.heap.keys := (gap_frame ret.gap).1.trans (Edit.keys ..)
  refine ⟨?_,?_,dir,l,r,items,regs,old,agree,fun q mq g m => ret.entry.private_ q mq g (footprint_in_active old agree m)⟩
  · intro g c m
    have coord := post.coord_mem m
    let sl := ret.entry.scene.slots g c m
    have resident (f : Bool) : ret.room c.point f∈h.keys := by
      have off : ret.room c.point f∉bankIds post.bank := by
        intro hit; simp only [bankIds,sideIds,List.mem_append] at hit
        rcases hit with (hit|hit)|(hit|hit) <;> exact ret.entry.bankPrivate _ _ _ hit c.point coord f rfl
      rw [keys,searchKeys]
      simp only [Finset.mem_sdiff,List.mem_toFinset];exact ⟨⟨sl.resident f,off⟩,ret.safe c.point coord f⟩
    have live := Retained.read_live (s.refs c.point coord).2.2.1
    change post.loc c.point∈h.keys at live
    rw [keys] at live;simp only [Finset.mem_sdiff,List.mem_toFinset] at live
    have hd : read h (post.loc c.point) 7=read ret.searched (post.loc c.point) 7 := by
      apply (congrArg (fun heap => read heap (post.loc c.point) 7) ret.stitched).trans
      rw [stitch_frame _ _ _ _ _ 7 (by intro eq;contradiction) (by intro eq;contradiction) (by intro eq;contradiction)]
      simp only [ret.publicHeap,FingerTree.Code.read,eraseAll_lookup,live.2,live.1.2,ite_false]
    have intact (i) (f : Fin 9) (a : f≠0) (b : f≠1) (z : f≠2) (d : f≠5) :
        read ret.searched i f=read ret.prepared.heap i f :=
      ((gap_frame ret.gap).2 i f (fun _ _ => ⟨.inr ⟨a,b,z⟩,.inr d⟩)).trans (Edit.read_same _ _ _ _ (.inr d))
    exact ⟨hd.trans ((intact _ 7 (by decide) (by decide) (by decide) (by decide)).trans sl.first),
      (ret.raw_room legal gone coord true 3).trans ((intact _ 3 (by decide) (by decide) (by decide) (by decide)).trans sl.second),resident⟩
  · intro g c m
    obtain ⟨i,mem,oc,_,id⟩ := old.members (coords_ g c m)
    rw [←agree _ (post.coord_mem m),id];exact (old.refs i mem).2.1 g c oc

theorem GapReturn.equal_rooms (ret : GapReturn post raw prior h) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (old : ∀q∈(A++B).map Cell.point,∀j : Fin 9,j∈[4,5,6,7] → read was (prior q true) j=some .nil) :
    ∀q∈coords,∀j : Fin 9,j∈[4,5,6,7] → read h (ret.room q true) j=some .nil := by
  intro q coord j field
  have high : j≠0 ∧ j≠1 ∧ j≠2 ∧ j≠3 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at field
    rcases field with rfl|rfl|rfl|rfl <;> decide
  have read_ : read ret.searched (ret.room q true) j=read ret.prepared.heap (ret.room q true) j := by
    have remote (e : Point×Point) (ge : gapPartner (J) e) : ret.room q true≠post.loc e.2 := by
      have member : post.loc e.2∈used := active_cases.mpr (.inr (.inr (.inr (List.mem_map_of_mem (f:=post.loc) (post.coord_of_vertex ge.1.2.1)))))
      exact fun eq => ret.entry.private_ q coord true (eq.symm ▸ member)
    have a := (gap_frame ret.gap).2 (ret.room q true) j (fun e ge => ⟨.inr ⟨high.1,high.2.1,high.2.2.1⟩,.inl (remote e ge)⟩)
    have away : ret.room q true∉post.guards.right.head?.map post.loc := by
      rintro hit;obtain ⟨z,hq,eq⟩ := Option.mem_map.mp hit
      have cut : (J).visible=post.guards.left++I.report (J)++post.guards.right := JoinDelete.chain_splice gone legal.union_shrinks
        (fun a ha ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp ha)) ne) post.guards.publicCut
      have hv : z∈(J).visible := cut ▸ List.mem_append_right _ (List.mem_of_head? hq)
      have member : post.loc z∈used := active_cases.mpr (.inr (.inr (.inr (List.mem_map_of_mem (f:=post.loc) (post.coord_of_vertex (mem_upperChain.mp hv))))))
      exact ret.entry.private_ _ coord true (eq ▸ member)
    exact a.trans (Edit.read_same _ _ _ _ (.inl away))
  change read h _ j=_
  rw [ret.raw_room legal gone coord true j,read_]
  by_cases prev : q∈(A++B).map Cell.point
  · exact ret.entry.readRoom q prev true j high.1 _ (old q prev j field)
  · exact (ret.entry.newRooms q coord prev).2 j high.2.2.2

end DCH.Merger.Physical.PaperReplace
