module

public import DCH.Merger.Machine.ReplaceContinuation
public import DCH.Merger.Machine.ReplacePrivateReturn
public import DCH.Merger.Machine.ReplaceLinkedCall

/-! The disjoint-domain branch with an empty opposite input. All new public
predecessors are on the edited source. This discharges the bridge and
report premises using the same source tables as general Replace. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation SharedHandle.Alignment BridgeCode TwoSource
open scoped Classical

theorem single_exclusive {I : Inputs} {d : Bool} (e : I.side (!d)=[]) : exclusive I := by
  cases d <;> simp_all [exclusive,Inputs.side]

theorem single_incoming {I : Inputs} {d : Bool} (legal : I.Legal) (e : I.side (!d)=[]) (h : Storage) (loc : Point→ℕ) :
    Incoming h I loc ↔ ∀q∈I.visible,read h (loc q) 5=some .nil := by
  have same := Solo.visible d legal e
  have owner (p) (hp : p∈I.visible) : chooseSide I p=d := by
    rw [same] at hp
    cases d <;> simp_all [chooseSide,Inputs.side]
  have absent {p q} (hp : p∈I.visible) (adj : Adjacent (upperVertices I.points) q p) : q∈I.side (chooseSide I p) := by
    rw [owner p hp,←same];exact mem_upperChain.mpr adj.1
  constructor
  · intro inc p hp
    obtain ⟨b,rd,g⟩ := inc p hp
    cases b with
    | none => exact rd
    | some q =>
      obtain ⟨edge,off⟩ := (g q).mp rfl
      exact (off (absent hp edge)).elim
  · intro rows p hp
    refine ⟨none,rows p hp,?_⟩
    intro q
    constructor
    · intro bad;cases bad
    · rintro ⟨edge,off⟩;exact (off (absent hp edge)).elim

def single_atlas {I : Inputs} {d : Bool} (e : I.side (!d)=[]) (src : Bool→List Cell) : Capture.Atlas I src where
  data _ _ := none
  genuine _ _ _ _ _ h := by contradiction
  members _ _ _ _ _ h := by contradiction
  covers g c _ f q _ mixed _ := by
    have nm (x y : Point) : ¬ Overlay.Mixed I.left.toFinset I.right.toFinset x y := by
      cases d <;> simp_all [Inputs.side,Overlay.Mixed]
    cases f <;> exact False.elim (nm _ _ mixed)

theorem SplicePost.single_bridge_rows {was t I d p L dir l r A B es xs slots}
    (post : SplicePost was t I d p L dir l r A B es xs slots) (legal : LegalReplace I d p L)
    (points : (cells d A B).map Cell.point=I.side d) (oldLegal : I.Legal) (empty : I.side (!d)=[]) (old : Incoming was I (locate es)) :
    Incoming t.heap (I.replace d p L) post.loc := by
  let J := I.replace d p L
  have e := (Solo.other_after I d p L).trans empty
  apply (single_incoming legal.result e _ _).mpr
  intro q hq
  have next := (Solo.visible d legal.result e) ▸ hq
  have field := (single_incoming oldLegal empty _ _).mp old
  obtain ⟨m,_,act⟩ := post.staged
  let src := Capture.patched (fun g => cells g A B) d post.guards.before xs post.guards.after_
  have pts : (src d).map Cell.point=J.side d := by cases d <;> first | exact act.left | exact act.right
  obtain ⟨c,hc,pt⟩ := List.mem_map.mp (pts ▸ next)
  have original (mem : c∈cells d A B) : read t.heap (post.loc c.point) 5=some .nil := by
    have same := post.allHandles c.point (List.mem_map_of_mem (Retained.side_in mem))
    rw [same.2]
    apply field
    rw [Solo.visible d oldLegal empty]
    exact points ▸ List.mem_map_of_mem (f:=Cell.point) mem
  rw [←pt]
  change c∈Capture.patched _ d _ xs _ d at hc
  simp only [Capture.patched,ite_true,List.mem_append] at hc
  rcases hc with (before|fresh)|after_
  · apply original;rw [post.guards.source];exact List.mem_append_left _ before
  · exact post.freshLinks c fresh 5 (by decide)
  · apply original;rw [post.guards.source];exact List.mem_append_right _ (.tail _ after_)

theorem SplicePost.single_bypasses {was t I d p L dir l r A B es xs slots}
    (post : SplicePost was t I d p L dir l r A B es xs slots) (empty : I.side (!d)=[]) :
    Capture.bankIds post.bank=[] := by
  have impossible (z : IncidentSeed (I.side d).toFinset (I.side (!d)).toFinset post.view.old) : False := by
    cases z with
    | left r a b fixed _ _ | right r a b fixed _ _ => simp only [empty,List.toFinset_nil,Finset.notMem_empty] at fixed
  have nil_ : post.seeds.rows=[] := List.eq_nil_iff_forall_not_mem.mpr (fun z _ => impossible z)
  have banks (g) : post.bank g=[] := by
    have h := post.pairs g
    simp only [SeedPacket.pairs,SeedPacket.edited,SeedPacket.fixed,nil_,List.filterMap_nil,List.map_nil,List.toFinset_nil,ite_self,Finset.filter_empty] at h
    simpa [savedPairs] using h
  simp [Capture.bankIds,Capture.sideIds,Capture.groupIds,savedArcs,banks]

theorem stored_single {m I d dir l r A B es room} (old : Ready m I dir l r A B es) (empty : I.side (!d)=[])
    (index : Rooms.EmptyIndex m.heap (locate es) A B room) :
    (single_atlas empty (fun g => cells g A B)).Stored m.heap (locate es) room ∧
    EqualityFields m.heap room (fun _ _ _ => none) (fun g => cells g A B) := by
  refine ⟨⟨fun _ c h => index.slots c.point (List.mem_map_of_mem (Retained.side_in h)),?_⟩,?_⟩
  · intro g c mem
    obtain ⟨e,he,oc,_,id⟩ := old.members mem
    rw [id];exact (old.refs e he).2.1 g c oc
  · intro g c mem f
    exact index.fields c.point (List.mem_map_of_mem (Retained.side_in mem)) (EqualityIndex.field g f) (by cases g <;> cases f <;> decide)

def singleRemove (d : Bool) : Routine R F := .seq 5 (.seq 5 (spliceEntry d) (exchangeRooms d)) reportProgram

def singleConstant := max (entryTime false 0) (entryTime true 0) + reportCost 0 + emitCost + rowStep.cost + 90

theorem single_cost (d : Bool) (n k : ℕ) : entryTime d n+1+(22*n+25)+1+
    (reportCost 0+k*(emitCost+2+(rowStep.cost+2)))≤singleConstant*(1+n+k) := by
  have base : entryTime d 0≤max (entryTime false 0) (entryTime true 0) := by cases d;exact le_max_left ..;exact le_max_right ..
  have linear : entryTime d n=entryTime d 0+29*n := by simp only [entryTime,sourceTime,Nat.mul_zero];omega
  rw [linear,Nat.mul_add singleConstant,Nat.mul_add singleConstant,Nat.mul_one]
  have kp : emitCost+2+(rowStep.cost+2)≤singleConstant := by unfold singleConstant;omega
  have np : 51≤singleConstant := by unfold singleConstant;omega
  have nlen := Nat.mul_le_mul_right n np
  have klen := Nat.mul_le_mul_right k kp
  rw [Nat.mul_comm k]
  have boot : entryTime d 0+reportCost 0+27≤singleConstant := by unfold singleConstant;omega
  omega

/-- The entry state used by the linked routine has exactly the start label,
registers and marshalled heap of its public invocation. -/
theorem public_entry_evaluates (P : Routine R F) (s : P.machine.State) (addr : ℕ) (L : List Point)
    (reuse : Point→Option ℕ) (res : CallResult (interface P).machine.State)
    (ev : (interface P).evaluates (P.state P.first (entryStore P s addr L reuse)) res) :
    let a := (interface P).marshalUsing s reuse L
    (interface P).evaluates ((interface P).start a.state P.first (.ptr addr) a.head) res := ev

private theorem determined {P : Program} {s : P.machine.State} {r : CallResult P.machine.State}
    (ev : P.evaluates s r) {Q : CallResult P.machine.State→Prop} (ok : Q r) :
    (∃out,P.evaluates s out) ∧ ∀out,P.evaluates s out → Q out :=
  ⟨⟨r,ev⟩,fun _ e => (Program.evaluation_unique (P:=P) e ev) ▸ ok⟩

set_option maxHeartbeats 550000 in
set_option maxRecDepth 8000 in
/-- Complete public call for a disappearing pivot with an empty opposite
source, using the shared general-merger layout. The live bound is inductive
through repeated calls, including deleting the final point. -/
theorem single_remove (d : Bool) (s : (singleRemove d).machine.State) (I : Inputs) (p : Point) (L : List Point)
    (A B : List Cell) (loc : Point→ℕ) (room : Point→Bool→ℕ)
    (rep : EntryImage s.heap I loc (fun g => cells g A B)) (idx : Rooms.EmptyIndex s.heap loc A B room)
    (priv : Rooms.PrivateTable s.heap I loc A B room) (capacity : s.heap.keys.card≤5*(I.left.length+I.right.length)+3)
    (empty : I.side (!d)=[]) (legal : LegalReplace I d p L) (gone : p∉(I.replace d p L).points)
    (reuse : Point→Option ℕ) (policy : ∀q∈L,∀i,reuse q=some i → (basesOf A B).owns I q i) :
    let P := singleRemove d
    let abi := interface P
    let pack := abi.marshalUsing s reuse L
    let start := abi.start pack.state P.first (.ptr (loc p)) pack.head
    let J := I.replace d p L
    (∃ out,abi.evaluates start out) ∧ ∀out,abi.evaluates start out →
      ∃ (A' B' : List Cell) (table_ : LocatorTable) (room' : Point→Bool→ℕ),
        EntryImage out.state.heap J table_.locate (fun g => cells g A' B') ∧
        Rooms.EmptyIndex out.state.heap table_.locate A' B' room' ∧ Rooms.PrivateTable out.state.heap J table_.locate A' B' room' ∧
        table_.Valid J ∧ (∀q∈I.visible,q∈J.visible → table_.locate q=loc q) ∧
        out.output=(I.report J).map table_.locate ∧
        out.time≤singleConstant*(1+L.length+out.output.length) ∧
        out.peak≤s.heap.keys.card+5*L.length+4+(I.report J).length ∧
        out.state.heap.keys.card≤5*(J.left.length+J.right.length)+3 := by
  dsimp only
  let P := singleRemove d
  let J := I.replace d p L
  let start := entryStore P s (loc p) L reuse
  obtain ⟨dir,l,r,es,regs,old,agree,private_⟩ := priv
  let atlas := single_atlas empty (fun g => cells g A B)
  have oldIndex : Rooms.EmptyIndex s.heap (locate es) A B room := ⟨fun q h => agree q h ▸ idx.slots q h,idx.fields,idx.incoming,idx.unique⟩
  obtain ⟨arcs,slots⟩ := stored_single old empty oldIndex
  have physical : atlas.Stored s.heap loc room := by
    refine ⟨fun g c mem => ?_,fun g c mem => ?_⟩
    · rw [←agree c.point (List.mem_map_of_mem (Retained.side_in mem))];exact arcs.slots g c mem
    · rw [←agree c.point (List.mem_map_of_mem (Retained.side_in mem))];exact arcs.backlink g c mem
  have inactive := (Solo.other_after I d p L).trans empty
  obtain ⟨xs,t,splice_,post,stable,shown,bytes⟩ := public_splice_at P d s I p L A B loc rep old agree legal gone
    (single_exclusive empty) (single_exclusive inactive) reuse policy atlas room physical _ slots
  have rank : t.size≤s.heap.keys.card+3*L.length := by simpa only [post.single_bypasses empty,List.length_nil,Nat.add_zero] using bytes
  have gm : post.guards.old∈cells d A B := (congrArg (fun cs => post.guards.old∈cs) post.guards.source).mpr (List.mem_append_right _ List.mem_cons_self)
  have pm : p∈(A++B).map Cell.point := post.guards.point ▸ List.mem_map_of_mem (f:=Cell.point) (Retained.side_in gm)
  have separate : room p true≠room p false := fun eq => Bool.noConfusion (idx.unique p pm p pm true false eq).2
  obtain ⟨u,run,⟨ex⟩⟩ := post.exchange legal old atlas arcs separate private_
  have oldLinks : Incoming s.heap I (locate es) := by
    apply (single_incoming old.legal empty _ _).mpr
    intro q hq
    have sm := upperVertices_subset _ (mem_upperChain.mp hq)
    have coords : q∈(A++B).map Cell.point := by simpa [Inputs.points,←old.left,←old.right] using sm
    rw [agree q coords];exact (single_incoming old.legal empty _ _).mp rep.bridges q hq
  have incoming := post.single_bridge_rows legal (old.side_points d) old.legal empty oldLinks
  obtain ⟨res,tail_,out,img,time,peak,keys,_,writes,regs',ready⟩ := ex.finish legal gone shown incoming
  obtain ⟨room',rooms',privacy⟩ := ex.renew legal gone old atlas arcs oldIndex private_
  have partition := JoinDelete.chain_splice gone legal.union_shrinks
    (fun a ha ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp ha)) ne) post.guards.publicCut
  obtain ⟨index_,table_⟩ := publish_rooms rooms' privacy partition writes ready
  have linked := Routine.seq_runs 5 splice_ run
  obtain ⟨final_,exec_,output,heap,_,tm,pk⟩ := prefix_evaluation linked tail_
  have e : (interface P).evaluates (P.state P.first start) final_ := exec_
  apply determined (P:=interface P) (public_entry_evaluates P s (loc p) L reuse final_ e)
  let tab : LocatorTable := ⟨post.loc,(interface P).read final_.state⟩
  have chain : (fun g => cells g (post.chain false) (post.chain true))=post.chain := by funext g;cases g <;> rfl
  have state : EntryImage final_.state.heap J post.loc post.chain := heap ▸ img
  have valid : tab.Valid J := state.read_wide (t:=final_.state) P
  have newOutput : final_.output=(I.report J).map post.loc := output.trans out
  have sz := ex.size
  have space : final_.state.heap.keys.card=u.size := (congrArg (fun h : Storage => h.keys.card) heap).trans (congrArg Finset.card keys)
  have pts : post.guards.before.map Cell.point++p::post.guards.after_.map Cell.point=I.side d := by
    simp only [←old.side_points d,post.guards.source,List.map_append,List.map_cons,post.guards.point]
  obtain ⟨_,_,stg⟩ := post.staged
  have next : (post.chain d).map Cell.point=J.side d := by cases d <;> first | exact stg.left | exact stg.right
  have len := congrArg List.length pts
  have len' := congrArg List.length next
  simp only [SplicePost.chain,Capture.patched,ite_true,List.length_map,List.length_append,List.length_cons] at len len'
  have count := congrArg List.length post.packetPoints
  simp only [List.length_map] at count
  have nsize : J.left.length+J.right.length+1=I.left.length+I.right.length+L.length := by
    have sideCount (K : Inputs) : K.left.length+K.right.length=(K.side d).length+(K.side (!d)).length := by cases d <;> simp [Inputs.side,Nat.add_comm]
    have other : J.side (!d)=I.side (!d) := Solo.other_after I d p L
    rw [sideCount J,sideCount I,other]
    omega
  refine ⟨post.chain false,post.chain true,tab,room',chain ▸ state,heap ▸ index_,heap ▸ table_,valid,
    fun q h _ => stable q h,newOutput,?_,?_,?_⟩
  · rw [newOutput,List.length_map];exact tm.trans ((Nat.add_le_add_left time _).trans (single_cost d _ _))
  · exact pk.trans (by omega)
  · exact space.le.trans (show u.size≤5*(J.left.length+J.right.length)+3 by omega)

end DCH.Merger.Physical.PaperReplace
