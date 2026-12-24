module

public import DCH.Merger.Machine.ReplacePurgedState
public import DCH.Merger.Machine.BridgeFiniteBinding

/-! Build the common input of FindBridge on the heap of the actual Remove
and source splice. New rooms come from a bounded scan of the packet. All
three classes of old rows (rooms, historical contacts, bypasses) survive. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture Rooms
open scoped Classical

variable {was : Storage} {t u v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
variable {post : SplicePost was t I d p L dir l r A B es xs slots} {room : Point→Bool→ℕ}
  {atlas : Atlas I (fun g => cells g A B)}

def prepareBridges : Routine R F := .seq 5 (Capture.purge.code 5) Rooms.newRooms

private theorem installed_directory {h k : Storage} {rs} (inst : Installed h k rs) {arcs} (old : BridgeCode.Directory h arcs) :
    BridgeCode.Directory k arcs := by
  induction old with
  | nil => exact .nil
  | cons a as src dst link pay next ih =>
    exact .cons a as (inst.copy_read (by decide) src) (inst.copy_read (by decide) dst) (inst.copy_read (by decide) link)
      ⟨inst.copy_read (by decide) pay.1,base_copy pay.2 (fun f hf => inst.read_old (by
        obtain ⟨_,lk,_,_⟩ := pay.2;exact Finmap.mem_of_lookup_eq_some lk) _ (.inr (by rcases hf with rfl|rfl <;> decide)))⟩ ih

structure BridgeEntry (post : SplicePost was t I d p L dir l r A B es xs slots)
    (prior : Point→Bool→ℕ) (v : Mem) (room' : Point→Bool→ℕ) where
  scene : CrossingRoute.Scene (I.replace d p L) v post.chain (headers l r) post.bank post.loc room'
  contacts : OldContacts I v.heap post.loc room' p
  publicRows : ∀q∈I.visible,∃b,HasPayload v.heap ⟨post.loc q,b,q⟩
  carried : ∀q∈(A++B).map Cell.point,room' q=prior q
  unique : ∀q∈(post.chain false++post.chain true).map Cell.point,∀z∈(post.chain false++post.chain true).map Cell.point,
    ∀f g,room' q f=room' z g → q=z ∧ f=g
  private_ : ∀q∈(post.chain false++post.chain true).map Cell.point,∀f,room' q f∉activeRows dir l r (post.chain false) (post.chain true) post.loc
  readRoom : ∀q∈(A++B).map Cell.point,∀g j,j≠0 → ∀w,read was (prior q g) j=some w → read v.heap (room' q g) j=some w
  pivot : read v.heap (post.loc p) (SharedHandle.side d)=some (.ptr post.guards.old.addr) ∧ HasPayload v.heap post.guards.old
  oldRooms : ∀q∈(A++B).map Cell.point,Room v.heap post.loc room' q
  freshAway : ∀q∈(post.chain false++post.chain true).map Cell.point,q∉(A++B).map Cell.point → ∀g,room' q g∉t.heap.keys
  newRooms : ∀q∈(post.chain false++post.chain true).map Cell.point,q∉(A++B).map Cell.point →
    (∀f,read v.heap (room' q f) 0=some .nil) ∧ ∀j : Fin 9,j≠3 → read v.heap (room' q true) j=some .nil
  newFinite : ∀q∈(post.chain false++post.chain true).map Cell.point,q∉(A++B).map Cell.point →
    ∀j : Fin 9,j=5 ∨ j=6 → read v.heap (room' q false) j=some .nil
  allRooms : ∀q f,room' q f∈v.heap.keys
  bankPrivate : ∀g f,∀i∈groupIds (post.bank g) f,∀q∈(post.chain false++post.chain true).map Cell.point,∀a,i≠room' q a
  active : ∀i∈activeRows dir l r (post.chain false) (post.chain true) post.loc,∀f : Fin 9,f≠7 → read v.heap i f=read t.heap i f
  ports : ∀k : Reg,k∉[0,32,33,34,35,36,37] → v.reg k=t.reg k
  size : v.size=t.size+2*L.length
  roomOrigin : ∀q g,(∃u∈(A++B).map Cell.point,room' q g=prior u g) ∨ room' q g∉t.heap.keys ∨ room' q g=l
  unused : ∀q,q∉(A++B).map Cell.point → q∉(post.chain false++post.chain true).map Cell.point → ∀f,room' q f=l
  oldSeven : ∀i∈was.keys,i∈t.heap.keys → read v.heap i 7=read t.heap i 7
  foreign : ∀i∈t.heap.keys,∀f : Fin 9,f≠7 → (f≠0 ∨ ∀q∈(A++B).map Cell.point,∀g,prior q g≠i) → read v.heap i f=read t.heap i f

/-- The reciprocal marks removed before searching, on the new room heap. -/
def CutMarks (was current : Storage) (A B : List Cell) (p : Point) (raw : Bool→Option Data)
    (room room' : Point→Bool→ℕ) :=
  ∀q∈(A++B).map Cell.point,∀g,read current (room' q g) 0=
    if room q g∈touched p room raw then some .nil else read was (room q g) 0

theorem SplicePost.prepare_bridges (post : SplicePost was t I d p L dir l r A B es xs slots)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es)
    (atlas : Atlas I (fun g => cells g A B)) (arcs : atlas.Stored was (locate es) room)
    (private_ : ∀q∈(A++B).map Cell.point,∀f,room q f∉footprint dir l r A B es)
    (uniq : ∀q∈(A++B).map Cell.point,∀z∈(A++B).map Cell.point,∀f g,room q f=room z g → q=z ∧ f=g) :
    ∃v room',prepareBridges.Runs t v (Capture.purge.cost+22*L.length+8) (t.size+2*L.length) ∧
      Nonempty (BridgeEntry post room v room') ∧ CutMarks was v.heap A B p (atlas.data p) room room' := by
  have apart (q) (hq : q∈(A++B).map Cell.point) (z) (hz : z∈(A++B).map Cell.point) : room q true≠room z false :=
    fun eq => Bool.noConfusion (uniq q hq z hz true false eq).2
  obtain ⟨u,cut,⟨st⟩⟩ := post.purged_state old atlas arcs private_ apart
  have held (i : Reg) (hi : i∈[5,8,19,29]) := st.ports i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;rcases hi with rfl|rfl|rfl|rfl <;> decide)
  obtain ⟨v,rs,walk,inst,names,sz,blank,kept⟩ := allocate_after post u held st.staged
  have originalSize : u.size=t.size := by change u.heap.keys.card=t.heap.keys.card;rw [st.heap,unmark_keys]
  let coords := (post.chain false++post.chain true).map Cell.point
  let former := (A++B).map Cell.point
  let used := activeRows dir l r (post.chain false) (post.chain true) post.loc
  obtain ⟨m,heap,state⟩ := st.staged
  have alive (i) (hi : i∈used) : i∈u.heap.keys := heap ▸ staged_rows_live state i hi
  have oldOff (i) (hi : i∈was.keys) : i∉rs.map Pair.handle := by
    rw [names];rintro hit;obtain ⟨c,mem,eq⟩ := List.mem_map.mp hit
    exact (post.freshHandles c mem).1 (eq ▸ hi)
  have each {c : Cell} (hc : c∈post.chain false++post.chain true) : ∃g,c∈post.chain g :=
    (List.mem_append.mp hc).elim (fun m => ⟨false,m⟩) (fun m => ⟨true,m⟩)
  have pick (q) (hq : q∈coords) (hn : q∉former) : ∃z∈rs,z.handle=post.loc q := by
    obtain ⟨c,hc,id⟩ := List.mem_map.mp hq
    obtain ⟨g,hg⟩ := each hc
    have fresh := (post.old_or_packet hg).resolve_left (fun mem => hn (id ▸ List.mem_map_of_mem (f:=Cell.point) mem))
    apply List.mem_map.mp;rw [names,←id];exact List.mem_map_of_mem (f:=fun c => post.loc c.point) fresh
  let key (q) := if h : q∈coords ∧ q∉former then (pick q h.1 h.2).choose else (⟨0,l,l⟩ : Pair)
  have chosen (q) (hq : q∈coords) (hn : q∉former) : key q∈rs ∧ (key q).handle=post.loc q := by
    simpa [key,hq,hn] using (pick q hq hn).choose_spec
  let room' (q : Point) (g : Bool) := if q∈former then room q g else (key q).room g
  have same (q) (hq : q∈former) : room' q=room q := by funext g;simp [room',hq]
  have newAddr (q) (hq : q∈coords) (hn : q∉former) (f) : (key q).room f∉u.heap.keys := by
    apply inst.fresh_rows.2;apply List.mem_flatMap.mpr;refine ⟨_,(chosen q hq hn).1,?_⟩
    cases f <;> simp [Pair.room,Pair.addrs]
  have unique (q) (hq : q∈coords) (z) (hz : z∈coords) (f g) (eq : room' q f=room' z g) : q=z ∧ f=g := by
    by_cases qo : q∈former <;> by_cases zo : z∈former <;> simp only [room',qo,zo,ite_true,ite_false] at eq
    · exact uniq q qo z zo f g eq
    · exact (newAddr z hz zo g (eq ▸ (st.rooms q qo).resident f)).elim
    · exact (newAddr q hq qo f (eq ▸ (st.rooms z zo).resident g)).elim
    · obtain ⟨id,fg⟩ := inst.distinct (chosen q hq qo).1 (chosen z hz zo).1 f g eq
      exact ⟨state.unique _ hq _ hz ((chosen q hq qo).2.symm.trans (id ▸ (chosen z hz zo).2)),fg⟩
  have keep (q) (hq : q∈former) : Room v.heap post.loc room' q := by
    let sl := st.rooms q hq
    have rc := atlas_slots_at atlas arcs hq
    have skey := Retained.read_live rc.first
    have hkey := Retained.read_live sl.first
    rw [←(post.allHandles q hq).1] at skey
    exact ⟨(same q hq) ▸ (inst.read_old hkey 7 (.inl (oldOff _ skey))).trans sl.first,
      (same q hq) ▸ inst.copy_read (by decide) sl.second,fun g => (same q hq) ▸ inst.extends (sl.resident g)⟩
  have get (q) (hq : q∈coords) : Room v.heap post.loc room' q := by
    by_cases old_ : q∈former
    · exact keep q old_
    · exact (blank _ (chosen q hq old_).1).slots.room (chosen q hq old_).2 (by funext g;simp [room',old_])
  have active (i) (hi : i∈used) (f : Fin 9) (hf : f≠7) : read v.heap i f=read t.heap i f :=
    (inst.read_old (alive i hi) f (.inr hf)).trans (st.active i hi f)
  have frame := SourceFrame.of_rows (h:=u.heap) (k:=v.heap) (fun i hi f hf => inst.read_old (alive i hi) f (.inr hf))
  have next := SourceFrame.staged state (heap ▸ frame)
  have ports (k : Reg) (hk : k∉[0,32,33,34,35,36,37]) : v.reg k=t.reg k := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
    exact (kept k (by simp only [temporary,List.mem_cons,List.not_mem_nil,or_false,not_or];tauto)).trans (st.ports k (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];tauto))
  have cells_ {g c} (hc : c∈post.chain g) : c∈post.chain false++post.chain true := by
    cases g <;> first | exact List.mem_append_left _ hc | exact List.mem_append_right _ hc
  have both {g c} (hc : c∈post.chain g) : c.point∈coords := List.mem_map_of_mem (cells_ hc)
  have sc : CrossingRoute.Scene (I.replace d p L) v post.chain (headers l r) post.bank post.loc room' := by
    refine ⟨?_,?_,?_,?_,?_,?_,fun _ c hc => get c.point (both hc),?_⟩
    · intro g;cases g <;> first | exact next.roots.leftSource | exact next.roots.rightSource
    · intro g;rw [←next.legal.side_canonical g];cases g <;> first | exact next.left | exact next.right
    · intro g;cases g
      · exact (ports 16 (by decide)).trans post.ports.2.2.2.2.2.2.1
      · exact (ports 17 (by decide)).trans post.ports.2.2.2.2.2.2.2.1
    · intro g;let b := st.saved g
      exact ⟨b.fits,b.live,b.sep,fun f => installed_directory inst (b.rows f),fun f => (kept _ (by unfold temporary;cases g <;> cases f <;> decide)).trans (b.heads f)⟩
    · intro g c hc;exact (next.stable.rows _ (List.mem_map_of_mem (cells_ hc))).1
    · intro g c hc;exact Retained.read_live (next.refs _ (both hc)).2.2.1
    · intro g c hc b hb eq;exact Bool.noConfusion (unique _ (both hc) _ (both hb) true false eq).2
  have contacts : OldContacts I v.heap post.loc room' p := by
    constructor
    intro l r adj mix nl nr
    obtain ⟨a,b,la,rb,_,_,ne,lt,rt⟩ := st.contacts.find l r adj mix nl nr
    have lm := ready_visible_coord old (mem_upperChain.mpr adj.1)
    have rm := ready_visible_coord old (mem_upperChain.mpr adj.2.1)
    exact ⟨a,b,la,rb,keep l lm,keep r rm,(same l lm) ▸ (same r rm) ▸ ne,
      (same l lm) ▸ inst.copy_read (by decide) lt,(same r rm) ▸ inst.copy_read (by decide) rt⟩
  have rowLive {as : List Arc} (rows : BridgeCode.Directory u.heap as) {i} (hi : i∈as.map Arc.row) : i∈u.heap.keys := by
    induction rows with
    | nil => simp at hi
    | cons a as rd _ _ _ _ ih =>
      rcases List.mem_cons.mp hi with rfl|m
      · exact Retained.read_live rd
      · exact ih m
  have bankPrivate (g f i) (hi : i∈groupIds (post.bank g) f) (q) (hq : q∈coords) (a : Bool) : i≠room' q a := by
    by_cases o : q∈former
    · have mem : i∈bankIds post.bank := by
        cases g <;> cases f <;> simp only [bankIds,sideIds,List.mem_append] <;> tauto
      rw [same q o]
      have key := slot_word (atlas_slots_at atlas arcs o) a
      exact fun eq => post.bypasses.2.2 _ mem (eq ▸ key.elim Retained.read_live (fun ⟨_,h⟩ => Retained.read_live h))
    · simp only [room',o,ite_false];exact fun eq => newAddr q hq o a (eq ▸ rowLive ((st.saved g).rows f) hi)
  have gm : post.guards.old∈cells d A B := (congrArg (fun cs => post.guards.old∈cs) post.guards.source).mpr (List.mem_append_right _ List.mem_cons_self)
  have om := Retained.side_in gm
  have safe (j) (mem : j∈footprint dir l r A B es) : j∉touched p room (atlas.data p) := by
    intro hit;obtain ⟨q,hq,f,eq⟩ := post.touched_owners atlas room j hit;exact private_ q hq f (eq ▸ mem)
  have pivot_ : read v.heap (post.loc p) (SharedHandle.side d)=some (.ptr post.guards.old.addr) ∧ HasPayload v.heap post.guards.old := by
    have prior (j) (mem : j∈footprint dir l r A B es) (f : Fin 9) : read u.heap j f=read t.heap j f := by simp [st.reads,safe j mem]
    have sh := prior _ (show post.guards.old.addr∈footprint dir l r A B es by
      simp only [footprint,List.mem_cons,List.mem_append];exact .inr (.inr (.inr (.inl (.inl (List.mem_map_of_mem om))))))
    have ba := prior _ (show post.guards.old.base∈footprint dir l r A B es by
      simp only [footprint,List.mem_cons,List.mem_append];exact .inr (.inr (.inr (.inl (.inr (List.mem_map_of_mem om))))))
    have src := post.retiring.2.1
    have rd : read u.heap (post.loc p) (SharedHandle.side d)=some (.ptr post.guards.old.addr) := by
      rw [st.reads];simp only [show SharedHandle.side d≠0 by cases d <;> decide,and_false,ite_false];exact src
    have pay := post.retiring.2.2
    have pre := base_copy pay.2 (fun f _ => ba f)
    exact ⟨inst.copy_read (by cases d <;> decide) rd,inst.copy_read (by decide) ((sh 0).trans pay.1),
      base_copy pre (fun f hf => inst.read_old (by obtain ⟨_,lk,_,_⟩ := pre;exact Finmap.mem_of_lookup_eq_some lk)
        f (.inr (by rcases hf with rfl|rfl <;> decide)))⟩
  have trace := Routine.seq_runs 5 cut walk
  refine ⟨v,room',trace.mono (by omega) (by omega),⟨sc,contacts,?_,same,unique,?_,?_,pivot_,keep,?_,?_,?_,?_,bankPrivate,active,ports,by omega,?_,?_,?_,?_⟩,?_⟩
  · intro q hq;obtain ⟨b,sh,row,lk,x,y⟩ := st.oldPublic q hq
    exact ⟨b,inst.copy_read (by decide) sh,base_copy ⟨row,lk,x,y⟩ (fun f hf =>
      inst.read_old (Finmap.mem_of_lookup_eq_some lk) f (.inr (by rcases hf with rfl|rfl <;> decide)))⟩
  · intro q hq f;by_cases o : q∈former
    · simpa only [same q o] using post.rooms_private old atlas arcs private_ q o f
    · simpa [room',o] using fun m => newAddr q hq o f (alive _ m)
  · intro q hq g j nonzero w rd
    have orig := Retained.read_live rd
    rw [same q hq]
    exact (inst.read_old ((st.rooms q hq).resident g) j (.inl (oldOff _ orig))).trans (st.readRoom q hq g j nonzero w rd)
  · intro q hq no g
    change q∉former at no
    have nk := newAddr q hq no g
    rw [st.heap,unmark_keys] at nk
    simpa [room',no] using nk
  · intro q hq new_
    change q∉former at new_
    have birth := blank _ (chosen q hq new_).1
    exact ⟨fun f => by simpa [room',new_] using birth.slots.empty f rfl,
      fun j hj => by simpa [room',new_,Pair.room] using birth.blank j hj⟩
  · intro q hq new_ f hf
    change q∉former at new_
    simpa [room',new_,Pair.room] using (blank _ (chosen q hq new_).1).incoming f hf
  · intro q f
    by_cases prior_ : q∈former
    · exact (same q prior_) ▸ inst.extends ((st.rooms q prior_).resident f)
    by_cases current : q∈coords
    · obtain ⟨c,mc,rfl⟩ := List.mem_map.mp current
      obtain ⟨g,m⟩ := each mc
      exact (sc.slots g c m).resident f
    · have hdr : l∈v.heap.keys := Retained.read_live (sc.sources false).forward.1
      simpa [room',prior_,key,current,Pair.room] using hdr
  · intro q g
    by_cases prev : q∈former
    · exact .inl ⟨q,prev,congrFun (same q prev) g⟩
    by_cases now : q∈coords
    · have unborn := newAddr q now prev g
      rw [st.heap,unmark_keys] at unborn
      exact .inr (.inl (by simpa [room',prev] using unborn))
    · exact .inr (.inr (by simp [room',prev,key,now,Pair.room]))
  · intro q notOld notNew f
    change q∉former at notOld
    change q∉coords at notNew
    simp [room',notOld,key,notNew,Pair.room]
  · intro i prior_ current
    have resident : i∈u.heap.keys := by rwa [st.heap,unmark_keys]
    rw [inst.read_old resident 7 (.inl (oldOff i prior_)),st.reads]
    simp
  · intro i live f notSeven safe
    have resident : i∈u.heap.keys := by rwa [st.heap,unmark_keys]
    have untouch : ¬(i∈touched p room (atlas.data p) ∧ f=0) := by
      rintro ⟨hit,hf⟩
      obtain ⟨q,hq,g,eq⟩ := post.touched_owners atlas room i hit
      exact (safe.resolve_left (fun ne => ne hf)) q hq g eq
    rw [inst.read_old resident f (.inr notSeven),st.reads,ite_eq_right untouch]
  · intro q m g
    have h := atlas_slots_at atlas arcs m
    have resident := (h.room rfl rfl).resident g
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp resident)
    have orig : read was (room q g) 0=some (row 0) := by simp [FingerTree.Code.read,lk]
    rw [same q m,inst.read_old ((st.rooms q m).resident g) 0 (.inr (by decide)),st.reads,orig]
    simp only [and_true]
    split <;> first | rfl | exact post.privateRows _ (private_ q m g) 0 _ orig

end DCH.Merger.Physical.PaperReplace
