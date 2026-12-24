module

public import DCH.Merger.Machine.ReplaceRoomImage
public import DCH.Merger.Machine.PaperSplicePublic

/-! Register the new coordinates after an exclusive source splice. The
saved packet head and the saved right neighbor delimit the traversal,
including an empty packet or an edit at either source endpoint. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Rooms
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open scoped Classical

def beginPacket : Code := .branch (.equal 29 5) (assign (.copy 8 36)) (assign (.copy 29 36))
def newRooms : Routine R F := .seq 5 (beginPacket.code 5) (scanTo 8 false)

private theorem first_next (w : Word) (xs : List Cell) : firstAt w xs=nextAt (xs.map Cell.addr) w := by cases xs <;> rfl

private theorem packet_path {h loc} {xs : List Cell} {stop}
    (links : Links h 1 (xs.map Cell.addr) stop)
    (backs : ∀q∈xs,read h q.addr 2=some (.ptr (loc q.point))) (live : ∀q∈xs,loc q.point∈h.keys) :
    PathTo stop h loc (fun _ => False) false xs := by
  induction xs with
  | nil => trivial
  | cons q qs ih =>
    refine ⟨(first_next stop qs).symm ▸ links.1,backs q List.mem_cons_self,live q List.mem_cons_self,by simp,
      ih links.2 (fun z hz => backs z (.tail _ hz)) (fun z hz => live z (.tail _ hz))⟩

theorem allocate_after {was t I d p L dir l r A B es xs slots}
    (post : SplicePost was t I d p L dir l r A B es xs slots) :
    ∀ (s : Mem), (∀i : Reg,i∈[5,8,19,29] → s.reg i=t.reg i) →
    (∃ m : Memory,s.heap=m.heap ∧ Staged m (I.replace d p L) dir l r
      (Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ false)
      (Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ true) post.loc I.visible) →
    ∃ u rs,newRooms.Runs s u (22*L.length+7) (s.size+2*L.length) ∧ Installed s.heap u.heap rs ∧
      rs.map Pair.handle=xs.map (fun q => post.loc q.point) ∧ u.size=s.size+2*L.length ∧
      (∀ z∈rs,z.Empty u.heap) ∧ ∀ k,¬temporary k → u.reg k=s.reg k := by
  intro input ports staged
  let pre := post.guards.before
  let tail_ := post.guards.after_
  let stop := word tail_.head?
  let src := Capture.patched (fun g => cells g A B) d pre xs tail_
  obtain ⟨m,heap,state⟩ := staged
  have thread : Thread m.heap (headers l r d) (src d) := by
    cases d <;> first | exact state.roots.leftSource | exact state.roots.rightSource
  have order : src d=pre++xs++tail_ := by simp [src,Capture.patched]
  have all := thread.forward.2
  rw [order,List.map_append,List.map_append] at all
  have ends : nextAt (tail_.map Cell.addr) .nil=stop := by cases h : tail_ <;> simp [nextAt,stop,h,word]
  have segments := (links_append _ _ _).mp all
  have section_ := ((links_append _ _ _).mp segments.1).2
  rw [ends] at section_
  have member {q : Cell} (hq : q∈xs) : q∈src false++src true := by
    have h : q∈src d := order ▸ List.mem_append_left _ (List.mem_append_right _ hq)
    cases d <;> first | exact List.mem_append_left _ h | exact List.mem_append_right _ h
  have live (q : Cell) (hq : q∈xs) : post.loc q.point∈m.heap.keys :=
    Retained.read_live ((state.refs _ (List.mem_map_of_mem (member hq))).1.choose_spec.primary)
  have path := packet_path (loc:=post.loc) section_ (fun q hq => (state.stable.rows _ (List.mem_map_of_mem (member hq))).1) live
  have offset : input.reg 8=stop := (ports 8 (by decide)).trans post.ports.2.2.2.1
  have nul : input.reg 5=.nil := (ports 5 (by decide)).trans post.ports.2.2.2.2.2.2.2.2.2.1
  have zero : input.reg 19=.scalar 0 := (ports 19 (by decide)).trans post.ports.2.2.2.2.2.2.2.2.1
  have arg : input.reg 29=head xs := (ports 29 (by decide)).trans post.packetHead
  let s := input.put 36 (firstAt stop xs)
  have init : beginPacket.exec input=some s := by
    cases h : xs with
    | nil => simp [beginPacket,Script.exec,Comparison.target,arg,h,nul,s,firstAt,head,assign,Atom.exec,Assignment.eval,offset]
    | cons q qs => simp [beginPacket,Script.exec,Comparison.target,arg,h,nul,s,firstAt,head,assign,Atom.exec,Assignment.eval]
  have disjoint := thread.unique
  rw [order,List.map_append,List.map_append] at disjoint
  have apart (q) (hq : q∈xs) : Word.ptr q.addr≠stop := by
    cases end_ : tail_ with
    | nil => simp [stop,end_,word]
    | cons z zs =>
      have free := (List.nodup_append.mp (List.nodup_cons.mp disjoint).2).2.2
      have a := free _ (List.mem_append_right _ (List.mem_map_of_mem (f:=Cell.addr) hq)) z.addr
        (by simp [end_])
      simpa [stop,end_,word] using a
  have distinct : (xs.map Cell.point).Nodup := by
    have order' := ((BaseChain.of_canonical (state.legal.side_canonical d)).increasing).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
    have points : (src d).map Cell.point=(I.replace d p L).side d := by cases d <;> first | exact state.left | exact state.right
    rw [←points,order,List.map_append,List.map_append] at order'
    exact (List.nodup_append.mp (List.nodup_append.mp order').1).2.1
  obtain ⟨u,rs,run,installed,names,keep⟩ := scan_to 8 (by unfold temporary;decide) stop s false post.loc (fun _ => False) xs
    (heap ▸ path) rfl offset apart nul zero
  have names' : rs.map Pair.handle=xs.map (fun c => post.loc c.point) := by
    have all : (selected false fun _ => False)=(fun _ => true) := rfl
    simpa [all] using names
  have nd : (rs.map Pair.handle).Nodup := by
    rw [names']
    change (xs.map (post.loc ∘ Cell.point)).Nodup
    rw [←List.map_map]
    apply distinct.map_on
    rintro x hx y hy
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact state.unique _ (List.mem_map_of_mem (member hq)) _ (List.mem_map_of_mem (member hz))
  have old {z : Pair} (hz : z∈rs) : z.handle∈s.heap.keys := by
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (names' ▸ List.mem_map_of_mem (f:=Pair.handle) hz)
    exact eq ▸ heap ▸ live _ hq
  have n := congrArg List.length post.packetPoints
  have count := congrArg List.length names'
  simp only [List.length_map] at n count
  have full := Routine.seq_runs 5 (beginPacket.sound 5 init).1 run
  refine ⟨u,rs,full.mono (by change 2+1+(22*xs.length+4)≤_;omega)
    (by change max input.size (input.size+2*xs.length)≤_;omega),installed,names',?_,
    fun z hz => (installed.empty nd (fun _ => old) hz).1,?_⟩
  · change u.heap.keys.card=_
    rw [installed.size,count,n];rfl
  · intro k hk
    exact (keep k hk).trans (Function.update_of_ne (fun eq => hk (by simp [temporary,eq])) ..)

theorem allocate_packet {was t I d p L dir l r A B es xs slots}
    (post : SplicePost was t I d p L dir l r A B es xs slots) :
    ∃ u rs,newRooms.Runs t u (22*L.length+7) (t.size+2*L.length) ∧ Installed t.heap u.heap rs ∧
      rs.map Pair.handle=xs.map (fun q => post.loc q.point) ∧ u.size=t.size+2*L.length ∧
      (∀ z∈rs,z.Empty u.heap) ∧ ∀ k,¬temporary k → u.reg k=t.reg k :=
  allocate_after post t (fun _ _ => rfl) post.staged

end DCH.Merger.Physical.PaperReplace.Rooms
