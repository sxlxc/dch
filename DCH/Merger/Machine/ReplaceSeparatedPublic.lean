module

public import DCH.Merger.Machine.ReplaceSeparatedArchive

/-! Public Replace for a disappearing pivot on either side of a horizontal
gap. The single bounded execution includes the source splice, actual bridge
search, deallocation, ordered report and the return to the creation image. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch
open scoped Classical

def separatedRemove (d : Bool) := appendGap d (liftRoutine (spliceEntry d))
def separatedConstant := max (entryTime false 0) (entryTime true 0)+29+gapConstant

theorem separated_cost (d : Bool) (n m : ℕ) : entryTime d n+gapConstant*(1+n+m)≤separatedConstant*(1+n+m) := by
  have c : entryTime d 0≤max (entryTime false 0) (entryTime true 0) := by cases d;exact le_max_left ..;exact le_max_right ..
  have k : entryTime d n=entryTime d 0+29*n := by simp only [entryTime,sourceTime,Nat.mul_zero];omega
  rw [k];unfold separatedConstant
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

variable {was : Storage} {t : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}

theorem SplicePost.source_count (post : SplicePost was t I d p L dir l r A B es xs slots)
    {m : Memory} (old : Ready m I dir l r A B es) :
    let J := I.replace d p L
    J.left.length+J.right.length+1=I.left.length+I.right.length+L.length := by
  let J := I.replace d p L
  have pts : post.guards.before.map Cell.point++p::post.guards.after_.map Cell.point=I.side d := by
    simp only [←old.side_points d,post.guards.source,List.map_append,List.map_cons,post.guards.point]
  obtain ⟨_,_,stg⟩ := post.staged
  have next : (post.chain d).map Cell.point=J.side d := by cases d <;> first | exact stg.left | exact stg.right
  have len := congrArg List.length pts
  have len' := congrArg List.length next
  simp only [SplicePost.chain,Capture.patched,ite_true,List.length_map,List.length_append,List.length_cons] at len len'
  have count := congrArg List.length post.packetPoints
  simp only [List.length_map] at count
  have sideCount (K : Inputs) : K.left.length+K.right.length=(K.side d).length+(K.side (!d)).length := by cases d <;> simp [Inputs.side,Nat.add_comm]
  have other : J.side (!d)=I.side (!d) := fixedSide ..
  dsimp only
  change J.left.length+J.right.length+1=_
  rw [sideCount J,sideCount I,other]
  omega

theorem SplicePost.source_bases (post : SplicePost was t I d p L dir l r A B es xs slots)
    {m n : Memory} (old : Ready m I dir l r A B es) {fs} (next : Ready n (I.replace d p L) dir l r (post.chain false) (post.chain true) fs) :
    (basesOf A B).update (basesOf (post.chain false) (post.chain true)) I d p (xs.map fun c => (c.point,c.base)) := by
  have lookup (b) (c : Cell) (m : c∈post.chain b) : basesOf (post.chain false) (post.chain true) b c.point=c.base := by
    exact next.base_id (show c∈cells b (post.chain false) (post.chain true) by cases b <;> exact m)
  constructor
  · intro b q mq away
    obtain ⟨c,mc,rfl⟩ := old.find mq
    apply Eq.trans _ (old.base_id mc).symm
    apply lookup
    rcases away with side|ne
    · change c∈cells b A B at mc
      simpa only [SplicePost.chain,Capture.patched,ite_eq_right side] using mc
    · exact post.keep_shell mc ne
  · intro q addr h
    obtain ⟨c,m,e⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    apply lookup
    simp only [SplicePost.chain,Capture.patched,ite_true]
    exact List.mem_append_left _ (List.mem_append_right _ m)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 800000 in
theorem separated_remove (d : Bool) (s : (separatedRemove d).machine.State) (I : Inputs) (p : Point) (L : List Point)
    (A B : List Cell) (loc : Point→ℕ) (room : Point→Bool→ℕ)
    (img : GapCreate.Image s.heap I A B loc room) (capacity : s.heap.keys.card≤5*(I.left.length+I.right.length)+3)
    {g : Bool} (split : Separated (I.side g).toFinset (I.side (!g)).toFinset)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (I.replace d p L).points)
    (legal : LegalReplace I d p L) (gone : p∉(I.replace d p L).points)
    (reuse : Point→Option ℕ) (policy : ∀q∈L,∀i,reuse q=some i → (basesOf A B).owns I q i) :
    let W := separatedRemove d
    let abi := wideInterface W
    let pack := abi.marshalUsing s reuse L
    let start := abi.start pack.state W.first (.ptr (loc p)) pack.head
    let J := I.replace d p L
    (∃out,abi.evaluates start out) ∧ ∀out,abi.evaluates start out →
      ∃(A' B' : List Cell) (tab : LocatorTable) (rooms : Point→Bool→ℕ),
        GapCreate.Image out.state.heap J A' B' tab.locate rooms ∧ tab.Valid J ∧
        (∀q∈J.visible,abi.read out.state (tab.locate q)=some q) ∧
        (basesOf A B).update (basesOf A' B') I d p pack.bases ∧
        (∀q∈I.visible,q∈J.visible → tab.locate q=loc q) ∧ out.output=(I.report J).map tab.locate ∧
        out.time+gapPotential J≤gapPotential I+separatedConstant*(1+L.length+out.output.length) ∧
        out.peak≤s.heap.keys.card+5*L.length+4+(I.report J).length ∧ out.state.heap.keys.card≤5*(J.left.length+J.right.length)+3 := by
  let W := separatedRemove d
  let P := spliceEntry d
  let J := I.replace d p L
  let z := P.state P.first (smallMemory (W.memory s))
  let origin := wideEntry W s (loc p) L reuse
  obtain ⟨dir,l,r,es,regs,old,agree,priv⟩ := img.private_
  obtain ⟨oldE,newE,atlas,arcs,renew⟩ := initial_archive old agree img.archive legal gone oldGP newGP split
  have actual : atlas.Stored s.heap loc room := by
    refine ⟨fun b c m => ?_,fun b c m => ?_⟩
    · rw [←agree c.point (List.mem_map_of_mem (Retained.side_in m))];exact arcs.slots b c m
    · rw [←agree c.point (List.mem_map_of_mem (Retained.side_in m))];exact arcs.backlink b c m
  have silent : EqualityFields s.heap room (fun _ _ _ => none) (fun b => cells b A B) := by
    intro b c m f
    exact img.equalities c.point (List.mem_map_of_mem (Retained.side_in m)) _ (by cases b <;> cases f <;> decide)
  have dis := GapCreate.split_exclusive split
  have ex := GapCreate.split_exclusive (shrink_separated legal split)
  obtain ⟨xs,packet,size,shown,indexed,aligned⟩ := public_packet_at P d z I p L A B loc img.public_ old agree legal reuse policy atlas room actual
  obtain ⟨t,run,post,bytes⟩ := splice_runs packet legal gone dis ex shown atlas room indexed _ silent
  have stable (q) (mq : q∈I.visible) := (post.stable q mq).trans (aligned q mq)
  have shown' : Doubly s.heap (I.visible.map post.loc) := (List.map_congr_left post.stable) ▸ shown
  have prev := incoming_congr img.public_.bridges (fun q h => agree q (ready_visible_coord old h))
  have hidden : HiddenClear s.heap I (locate es) := by
    intro q m no
    have coord : q∈(A++B).map Cell.point := by simpa [Inputs.points,←old.left,←old.right] using m
    rw [agree q coord];exact img.hidden q m no
  have entry : P.Runs (smallMemory origin) t (entryTime d L.length) (s.heap.keys.card+3*L.length+4) := by
    rw [←small_entry P W s (loc p) L reuse]
    exact run.mono le_rfl (by change (entryStore P z (loc p) L reuse).size≤s.heap.keys.card+2*L.length at size;omega)
  let inner := (origin.base (K:=R+R)).extra (R:=R)
  let outer := origin.extra (R:=R+R)
  have start := lift_routine entry inner outer
  simp only [smallMemory,inner,outer,Store.extend_base] at start
  obtain ⟨res,eval_,out,pub,⟨ret⟩,tm,pk,live⟩ := post.gap_evaluation old legal gone oldGP newGP dis ex oldE newE atlas indexed priv img.unique
    prev hidden shown' (liftRoutine P) origin inner outer start
  have ev := wide_start_eval W s (loc p) L reuse eval_
  refine ⟨⟨res,ev⟩,fun out' other => ?_⟩
  obtain rfl := Program.evaluation_unique (P:=wideInterface W) ev other
  let tab : LocatorTable := ⟨post.loc,(wideInterface W).read res.state⟩
  let small := reportProgram.state reportProgram.first (smallMemory (W.memory res.state))
  have valid : tab.Valid J := pub.read_wide (t:=small) reportProgram
  have sides : (fun b => cells b (post.chain false) (post.chain true))=post.chain := by funext b;cases b <;> rfl
  have resident := ret.resident legal gone
  have arch := renew post ret
  have resImg : GapCreate.Image res.state.heap J (post.chain false) (post.chain true) post.loc ret.room :=
    ⟨sides ▸ pub,resident.2.2,sides ▸ arch,ret.entry.unique,ret.hidden,ret.equal_rooms legal gone img.equalities⟩
  obtain ⟨rs,index⟩ := ret.indexed
  obtain ⟨fs,rd,_⟩ := index.table
  have pack := marshal_banks P W z s rfl reuse L
  have bas := post.source_bases old rd
  rw [packet.bases,pack.2.2] at bas
  have count := post.source_count old
  have lim := post.bypasses.2.1
  have budget := separated_cost d L.length res.output.length
  have report := congrArg List.length out
  simp only [List.length_map] at report
  change (entryStore P z (loc p) L reuse).size≤s.heap.keys.card+2*L.length at size
  refine ⟨post.chain false,post.chain true,tab,ret.room,resImg,valid,valid,bas,fun q h _ => stable q h,out,?_,?_,?_⟩
  · omega
  · change res.peak≤s.heap.keys.card+5*L.length+4+_;omega
  · change res.state.heap.keys.card≤5*((I.replace d p L).left.length+(I.replace d p L).right.length)+3;omega

end DCH.Merger.Physical.PaperReplace
