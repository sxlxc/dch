module

public import DCH.Merger.Machine.ReplaceWideDispatch

/-! Keep the entry and return contracts independent of bytecode labels
when linking the two continuations. The report and the locator read use
the same post-call heap. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch
open scoped Classical

theorem absent_pivot {I : Inputs} {d p L} (ok : I.Legal) (legal : LegalReplace I d p L)
    (ex : exclusive I) (removed : p∉L) : p∉(I.replace d p L).points := by
  obtain ⟨pre,post,cut⟩ := List.append_of_mem legal.present
  have ordered := (BaseChain.of_canonical (ok.side_canonical d)).increasing
  rw [cut] at ordered
  have left : p∉pre := fun h => ((List.pairwise_append.mp ordered).2.2 p h p List.mem_cons_self).false
  have right : p∉post := fun h => ((List.pairwise_cons.mp (List.pairwise_append.mp ordered).2.1).1 p h).false
  have next := (Solo.side_after I d p L).trans ((congrArg (splice p L) cut).trans (splice_at _ _ _ _ left))
  have other : p∉(I.side (!d)).toFinset := by
    have own := List.mem_toFinset.mpr legal.present
    cases d
    · exact Finset.disjoint_left.mp ex own
    · exact Finset.disjoint_left.mp ex.symm own
  rw [←side_union _ d,next,fixedSide]
  simpa only [Finset.mem_union,List.mem_toFinset,List.mem_append,not_or] using
    And.intro (And.intro ⟨left,removed⟩ right) (fun m => other (List.mem_toFinset.mpr m))

theorem SeparatedArchive.has_atlas {I : Inputs} {g : Bool} {h : Storage} {A B : List Cell} {loc room}
    (img : GapCreate.Image h I A B loc room) (oldGP : GeneralPosition I.points) (split : Separated (I.side g).toFinset (I.side (!g)).toFinset) :
    ∃atlas : Atlas I (fun b => cells b A B),atlas.Stored h loc room := by
  obtain ⟨_,_,_,_,_,ready,agree,_⟩ := img.private_
  have back (b) (c : Cell) (m : c∈cells b A B) := GapCreate.back_of_ready ready agree m
  cases img.archive with
  | pair gap rows stored => exact ⟨rows.atlas ready.side_points ready.legal oldGP (GapCreate.split_exclusive split) gap,stored,back⟩
  | empty no stored => exact ⟨emptyAtlas _ no,stored,back⟩

theorem public_test (W : Routine Width F) (s : W.machine.State) {I A B loc room} (rep : GapCreate.Image s.heap I A B loc room)
    (d : Bool) (p : Point) (L : List Point) (legal : LegalReplace I d p L) (oldGP : GeneralPosition I.points)
    {g : Bool} (split : Separated (I.side g).toFinset (I.side (!g)).toFinset)
    (reuse : Point→Option ℕ) (policy : ∀q∈L,∀i,reuse q=some i → (basesOf A B).owns I q i) :
    let origin := wideEntry W s (loc p) L reuse
    ∃m,testPivot.Runs origin m 12 origin.size ∧ m.heap=origin.heap ∧ m.reg 0=.ptr (loc p) ∧
      m.reg 1=((wideInterface W).marshalUsing s reuse L).head ∧ m.reg 2=(if p∈L then .ptr (loc p) else .nil) ∧
      origin.size≤s.heap.keys.card+2*L.length := by
  let P := spliceEntry d
  let z := P.state P.first (smallMemory (W.memory s))
  obtain ⟨dir,l,r,es,regs,old,agree,_⟩ := rep.private_
  obtain ⟨atlas,stored⟩ := SeparatedArchive.has_atlas rep oldGP split
  obtain ⟨xs,pack,sz,_,_,_⟩ := public_packet_at P d z I p L A B loc rep.public_ old agree legal reuse policy atlas room stored
  have entry := small_entry P W s (loc p) L reuse
  rw [entry] at pack sz
  obtain ⟨m,test,heap,p0,p1,_,flag⟩ := pack.evaluate_test d legal
  have same := agree p (ready_visible_coord old legal.exposed)
  rw [same] at flag
  exact ⟨m,test,heap,p0.trans rfl,p1.trans rfl,flag,sz⟩

structure SeparatedPost (h : Storage) (I J : Inputs) (d : Bool) (p : Point) (A B : List Cell)
    (loc : Point→ℕ) (bs : List (Point×ℕ)) (output : List ℕ) : Prop where
  represented : ∃(A' B' : List Cell) (key : Point→ℕ) (room : Point→Bool→ℕ), GapCreate.Image h J A' B' key room ∧
    (basesOf A B).update (basesOf A' B') I d p bs ∧ (∀q∈I.visible,q∈J.visible → key q=loc q) ∧ output=(I.report J).map key
  live : h.keys.card≤5*(J.left.length+J.right.length)+3

theorem SeparatedPost.public_table {W : Routine Width F} {s : W.machine.State} {I J d p A B loc bs output}
    (ret : SeparatedPost s.heap I J d p A B loc bs output) :
    ∃(A' B' : List Cell) (tab : LocatorTable) (room : Point→Bool→ℕ), GapCreate.Image s.heap J A' B' tab.locate room ∧
      tab.Valid J ∧ (∀q∈J.visible,(wideInterface W).read s (tab.locate q)=some q) ∧
      (basesOf A B).update (basesOf A' B') I d p bs ∧ (∀q∈I.visible,q∈J.visible → tab.locate q=loc q) ∧ output=(I.report J).map tab.locate := by
  obtain ⟨a,b,key,row,img,up,st,out⟩ := ret.represented
  let z := reportProgram.state reportProgram.first (smallMemory (W.memory s))
  let tab : LocatorTable := ⟨key,(wideInterface W).read s⟩
  have valid : tab.Valid J := img.public_.read_wide (t:=z) reportProgram
  exact ⟨a,b,tab,row,img,valid,valid,up,st,out⟩

end DCH.Merger.Physical.PaperReplace
