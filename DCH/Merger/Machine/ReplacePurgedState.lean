module

public import DCH.Merger.Machine.ReplaceSourceStorage

/-! Purge the cut incidences while retaining the source state, every old
public endpoint and the two contacts on each surviving mixed edge.
The old rooms remain available for installing the new descriptors. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture
open scoped Classical

variable {was : Storage} {t u : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}

theorem atlas_slots_at (atlas : Atlas I (fun g => cells g A B)) {h loc room} (stored : atlas.Stored h loc room)
    {q} (m : q∈(A++B).map Cell.point) : Slots h (loc q) (room q) (atlas.data q) := by
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp m
  exact (List.mem_append.mp hc).elim (fun ha => stored.slots false c ha) (fun hb => stored.slots true c hb)

theorem SplicePost.touched_owners (post : SplicePost was t I d p L dir l r A B es xs slots)
    (atlas : Atlas I (fun g => cells g A B)) (room : Point→Bool→ℕ) :
    ∀i∈touched p room (atlas.data p),∃q∈(A++B).map Cell.point,∃f,room q f=i := by
  have gm : post.guards.old∈cells d A B := (congrArg (fun cs => post.guards.old∈cs) post.guards.source).mpr (List.mem_append_right _ List.mem_cons_self)
  have pm : p∈(A++B).map Cell.point := post.guards.point ▸ List.mem_map_of_mem (f:=Cell.point) (Retained.side_in gm)
  have one (f i) (m : i∈Capture.addresses f p room (atlas.data p f)) :
      ∃q∈(A++B).map Cell.point,∃g,room q g=i := by
    cases eq : atlas.data p f with
    | none => simp [Capture.addresses,eq] at m
    | some a =>
      have member := (atlas.members d post.guards.old gm f a (by rwa [post.guards.point])).2.2
      simp only [Capture.addresses,eq,Option.map_some,Option.getD_some,List.mem_cons,List.not_mem_nil,or_false] at m
      exact m.elim (fun id => ⟨p,pm,f,id.symm⟩) (fun id => ⟨a.contact.point,List.mem_map_of_mem (Retained.side_in member),!f,id.symm⟩)
  intro i hit;exact (List.mem_append.mp hit).elim (one false i) (one true i)

theorem ready_visible_coord {m : Memory} (old : Ready m I dir l r A B es) {q} (h : q∈I.visible) : q∈(A++B).map Cell.point := by
  have owns := upperVertices_subset _ (mem_upperChain.mp h)
  simpa [Inputs.points,←old.left,←old.right] using owns

structure Purged (post : SplicePost was t I d p L dir l r A B es xs slots)
    (atlas : Atlas I (fun g => cells g A B)) (room : Point→Bool→ℕ) (u : Mem) where
  heap : u.heap=unmark t.heap (touched p room (atlas.data p))
  reads : ∀j f,read u.heap j f=if j∈touched p room (atlas.data p) ∧ f=0 then some .nil else read t.heap j f
  ports : ∀k : Reg,k∉[32,33,34] → u.reg k=t.reg k
  active : ∀i∈activeRows dir l r (post.chain false) (post.chain true) post.loc,∀f : Fin 9,read u.heap i f=read t.heap i f
  saved : ∀g,SavedRows u g (post.chain g) (post.bank g)
  staged : ∃m : Memory,u.heap=m.heap ∧ Staged m (I.replace d p L) dir l r (post.chain false) (post.chain true) post.loc I.visible
  rooms : ∀q∈(A++B).map Cell.point,Room u.heap post.loc room q
  readRoom : ∀q∈(A++B).map Cell.point,∀g j,j≠0 → ∀w,read was (room q g) j=some w → read u.heap (room q g) j=some w
  oldPublic : ∀q∈I.visible,∃b,HasPayload u.heap ⟨post.loc q,b,q⟩
  contacts : OldContacts I u.heap post.loc room p

theorem SplicePost.purged_state (post : SplicePost was t I d p L dir l r A B es xs slots)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es)
    (atlas : Atlas I (fun g => cells g A B)) {room : Point→Bool→ℕ} (arcs : atlas.Stored was (locate es) room)
    (private_ : ∀q∈(A++B).map Cell.point,∀f,room q f∉footprint dir l r A B es)
    (unique : ∀q∈(A++B).map Cell.point,∀z∈(A++B).map Cell.point,room q true≠room z false) :
    ∃u,(Capture.purge.code 5).Runs t u Capture.purge.cost t.size ∧ Nonempty (Purged post atlas room u) := by
  obtain ⟨u,run,heap,fields,saved,ports⟩ := post.purge atlas room arcs private_
  let ids := touched p room (atlas.data p)
  have only (i) (m : i∈ids) := post.touched_owners atlas room i m
  have oldAway (i) (mem : i∈footprint dir l r A B es) : i∉ids := by
    intro hit;obtain ⟨q,hq,f,eq⟩ := only i hit;exact private_ q hq f (eq ▸ mem)
  have same (i) (hin : i∉ids) (f) : read u.heap i f=read t.heap i f := by change i∉touched p room (atlas.data p) at hin;simp only [fields,hin,false_and,ite_false]
  have active (i) (mem : i∈activeRows dir l r (post.chain false) (post.chain true) post.loc) (f) : read u.heap i f=read t.heap i f := by
    apply same
    intro hit;obtain ⟨q,hq,g,eq⟩ := only i hit
    exact post.rooms_private old atlas arcs private_ q hq g (eq ▸ mem)
  have readRoom (q) (hq : q∈(A++B).map Cell.point) (g) (j : Fin 9) (nj : j≠0) (w) (rd : read was (room q g) j=some w) :
      read u.heap (room q g) j=some w := by
    rw [fields];simp only [nj,and_false,ite_false];exact post.privateRows _ (private_ q hq g) j w rd
  have rooms (q) (hq : q∈(A++B).map Cell.point) : Room u.heap post.loc room q := by
    let sl := atlas_slots_at atlas arcs hq
    have pt := post.allHandles q hq
    have alive (f) := slot_word sl f
    refine ⟨?_,readRoom q hq true 3 (by decide) _ sl.second,?_⟩
    · rw [fields];simp only [show (7 : Fin 9)≠0 by decide,and_false,ite_false]
      exact (pt.2 7).trans sl.first
    · intro f;rw [heap,unmark_keys]
      rcases alive f with nil_|⟨_,ptr⟩
      · exact Retained.read_live (post.privateRows _ (private_ q hq f) _ _ nil_)
      · exact Retained.read_live (post.privateRows _ (private_ q hq f) _ _ ptr)
  have geom := atlas.old_contacts arcs old.side_points p (fun l ml r mr => unique l (ready_visible_coord old ml) r (ready_visible_coord old mr))
  have oldSlots : OldContacts I u.heap post.loc room p := by
    constructor
    intro l r adj mix nl nr
    obtain ⟨a,b,la,rb,_,_,ne,lt,rt⟩ := geom.find l r adj mix nl nr
    have lm := ready_visible_coord old (mem_upperChain.mpr adj.1)
    have rm := ready_visible_coord old (mem_upperChain.mpr adj.2.1)
    exact ⟨a,b,la,rb,rooms l lm,rooms r rm,ne,readRoom l lm true 2 (by decide) _ lt,readRoom r rm false 2 (by decide) _ rt⟩
  obtain ⟨m,hm,st⟩ := post.staged
  refine ⟨u,run,⟨heap,fields,ports,active,saved,⟨_,rfl,SourceFrame.staged st (hm ▸ SourceFrame.of_rows (fun i hi f _ => active i hi f))⟩,rooms,readRoom,?_,oldSlots⟩⟩
  intro q hq
  obtain ⟨b,pay⟩ := post.oldPublic q hq
  have member := ready_visible_coord old hq
  obtain ⟨e,me,_,eq⟩ := old.item member
  have ioff : post.loc q∉ids := oldAway _ (by
    rw [post.stable q hq,←eq];simp only [footprint,List.mem_cons,List.mem_append];exact .inr (.inr (.inr (.inr (List.mem_map_of_mem me)))))
  obtain ⟨row,lk,x,y⟩ := pay.2
  have xx : read t.heap b 0=some (.scalar q.1) := by simp [FingerTree.Code.read,lk,x]
  have off : b∉ids := by
    intro hit;obtain ⟨z,hz,f,eq⟩ := only b hit
    have sl := atlas_slots_at atlas arcs hz
    rw [←eq] at xx
    rcases slot_word sl f with nil_|⟨_,ptr⟩
    · cases Option.some.inj (xx.symm.trans (post.privateRows _ (private_ z hz f) _ _ nil_))
    · cases Option.some.inj (xx.symm.trans (post.privateRows _ (private_ z hz f) _ _ ptr))
  exact ⟨b,(same _ ioff 0).trans pay.1,base_copy ⟨row,lk,x,y⟩ (fun f _ => same b off f)⟩

end DCH.Merger.Physical.PaperReplace
