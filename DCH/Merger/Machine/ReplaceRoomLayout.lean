module

public import DCH.Merger.Machine.ReplaceRetireRooms
public import DCH.Merger.Machine.BridgeSplicePurge

/-! Recover the separation of the replacement packet, archived rooms and
the removed public records from the old representation and the actual
marshaller. These are the side conditions for purging and retiring slots. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture
open scoped Classical

variable {was : Storage} {t : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}

theorem slot_word {h i room raw} (x : Slots h i room raw) (f : Bool) :
    (read h (room f) 0=some .nil) ∨ ∃ a,read h (room f) 0=some (.ptr a) := by
  cases eq : raw f with
  | none => exact .inl (x.empty f eq)
  | some w => exact .inr ⟨_,(x.used f w eq).edit⟩

theorem SplicePost.room_away (post : SplicePost was t I d p L dir l r A B es xs slots)
    (atlas : Atlas I (fun g => cells g A B)) (room : Point→Bool→ℕ) (arcs : atlas.Stored was (locate es) room)
    (private_ : ∀q∈(A++B).map Cell.point,∀f,room q f∉footprint dir l r A B es) :
    ∀g,∀ c∈patched (fun z => cells z A B) d post.guards.before xs post.guards.after_ g,
      ∀q∈(A++B).map Cell.point,∀f,c.addr≠room q f ∧ c.base≠room q f := by
  intro g c hc q hq f
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hq
  obtain ⟨side,member⟩ : ∃ side : Bool,v∈cells side A B := (List.mem_append.mp hv).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  have fields : Slots was (locate es q) (room q) (atlas.data q) := eq ▸ arcs.slots side v member
  have roomWord := slot_word fields f
  have oldKey : room q f∈was.keys := roomWord.elim Retained.read_live (fun ⟨_,h⟩ => Retained.read_live h)
  have away := private_ q hq f
  have wasOrNew : c∈A++B ∨ c∈xs := by
    by_cases hit : g=d
    · subst g;simp only [patched,ite_true,List.mem_append] at hc
      rcases hc with (pre|fresh)|last
      · exact .inl (Retained.side_in (d:=d) (show c∈cells d A B by rw [post.guards.source];exact List.mem_append_left _ pre))
      · exact .inr fresh
      · exact .inl (Retained.side_in (d:=d) (show c∈cells d A B by rw [post.guards.source];exact List.mem_append_right _ (.tail _ last)))
    · exact .inl (Retained.side_in (show c∈cells g A B from by simpa [patched,hit] using hc))
  constructor
  · intro equal
    rcases wasOrNew with old_|fresh
    · exact away (by rw [←equal];simp only [footprint,List.mem_cons,List.mem_append];exact .inr (.inr (.inr (.inl (.inl (List.mem_map_of_mem old_)))) ))
    · exact post.packetFresh c fresh (equal ▸ oldKey)
  · obtain ⟨m,heap,state⟩ := post.staged
    let src := patched (fun z => cells z A B) d post.guards.before xs post.guards.after_
    have th : Thread m.heap (headers l r g) (src g) := by cases g <;> first | exact state.roots.leftSource | exact state.roots.rightSource
    obtain ⟨row,lk,x,_⟩ := (Chain.hasPayload th.cells hc).2
    have xx : read t.heap c.base 0=some (.scalar c.point.1) := by rw [heap];simp [FingerTree.Code.read,lk,x]
    intro id
    rw [id] at xx
    rcases roomWord with nil_|⟨_,ptr⟩
    · cases Option.some.inj (xx.symm.trans (post.privateRows _ away _ _ nil_))
    · cases Option.some.inj (xx.symm.trans (post.privateRows _ away _ _ ptr))

theorem SplicePost.purge (post : SplicePost was t I d p L dir l r A B es xs slots)
    (atlas : Atlas I (fun g => cells g A B)) (room : Point→Bool→ℕ) (arcs : atlas.Stored was (locate es) room)
    (private_ : ∀q∈(A++B).map Cell.point,∀f,room q f∉footprint dir l r A B es) :
    let edits := touched p room (atlas.data p)
    ∃u,(Capture.purge.code 5).Runs t u Capture.purge.cost t.size ∧ u.heap=unmark t.heap edits ∧
      (∀j f,read u.heap j f=if j∈edits ∧ f=0 then some .nil else read t.heap j f) ∧
      (∀g,SavedRows u g (patched (fun g => cells g A B) d post.guards.before xs post.guards.after_ g) (post.bank g)) ∧
      ∀k,k∉[32,33,34] → u.reg k=t.reg k :=
  post.purge_bridges atlas room arcs private_ (post.room_away atlas room arcs private_)

theorem SplicePost.retirement_layout (post : SplicePost was t I d p L dir l r A B es xs slots) (legal : LegalReplace I d p L)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es)
    {room : Point→Bool→ℕ} {raw} (slots_ : Slots was (locate es p) (room p) raw)
    (apart : room p true≠room p false) (private_ : ∀f,room p f∉footprint dir l r A B es) :
    [post.guards.old.addr,post.guards.old.base,post.loc p,room p false,room p true].Nodup ∧
    (∀i∈[post.guards.old.addr,post.guards.old.base,post.loc p,room p false,room p true],i∈was.keys) ∧
    t.reg 49=.ptr (room p true) ∧ (∀i∈[post.guards.old.addr,post.guards.old.base,post.loc p],i∈footprint dir l r A B es) := by
  let c := post.guards.old
  have gm : c∈cells d A B := post.guards.source ▸ List.mem_append_right _ List.mem_cons_self
  have oldCell := Retained.side_in gm
  have pm : p∈(A++B).map Cell.point := post.guards.point ▸ List.mem_map_of_mem (f:=Cell.point) oldCell
  let ids := footprint dir l r A B es
  have sh : c.addr∈ids := by simp only [ids,footprint,List.mem_cons,List.mem_append];exact .inr (.inr (.inr (.inl (.inl (List.mem_map_of_mem oldCell)))))
  have ba : c.base∈ids := by simp only [ids,footprint,List.mem_cons,List.mem_append];exact .inr (.inr (.inr (.inl (.inr (List.mem_map_of_mem oldCell)))))
  obtain ⟨e,mem,_,ae⟩ := old.item pm
  have hd : post.loc p∈ids := by rw [post.stable p legal.exposed,←ae];simp [ids,footprint,List.mem_map_of_mem (f:=Item.addr) mem]
  obtain ⟨o,fo,at_⟩ := post.oldRoom
  have out : t.reg 49=.ptr (room p true) := at_.trans (Option.some.inj (fo.symm.trans slots_.first))
  obtain ⟨id,source,pay⟩ := post.retiring
  have bNotS : c.base≠c.addr := base_not_shell pay.2 pay
  obtain ⟨b,hp⟩ := post.oldPublic p legal.exposed
  have bnH : c.base≠post.loc p := base_not_shell pay.2 hp
  have hNotS : post.loc p≠c.addr := fun eq => old.indexed.separate p pm
    ((post.stable p legal.exposed).symm ▸ eq ▸ List.mem_map_of_mem (f:=Cell.addr) oldCell)
  have off (i) (hi : i∈ids) (f) : i≠room p f := fun id => private_ f (id ▸ hi)
  have nd : [c.addr,c.base,post.loc p,room p false,room p true].Nodup := by
    simp [bNotS.symm,bnH,hNotS.symm,off _ sh,off _ ba,off _ hd,apart.symm]
  have keys (f : Bool) : room p f∈was.keys := (slot_word slots_ f).elim Retained.read_live (fun ⟨_,h⟩ => Retained.read_live h)
  refine ⟨nd,?_,out,?_⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact Retained.read_live (Retained.payload_old old oldCell).1
    · exact by obtain ⟨_,lk,_,_⟩ := (Retained.payload_old old oldCell).2;exact Finmap.mem_of_lookup_eq_some lk
    · exact by rw [post.stable p legal.exposed];exact Retained.read_live (old.indexed.refs p pm).2.2.1
    · exact keys false
    · exact keys true
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> assumption

theorem SplicePost.retire (post : SplicePost was t I d p L dir l r A B es xs slots) (legal : LegalReplace I d p L)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es)
    {room : Point→Bool→ℕ} {raw} (slots_ : Slots was (locate es p) (room p) raw)
    (apart : room p true≠room p false) (private_ : ∀f,room p f∉footprint dir l r A B es) :
    ∃ u,(Rooms.retireRooms d).Runs t u 17 t.size ∧ u.size+5=t.size ∧
      u.heap=eraseAll t.heap [post.guards.old.addr,post.guards.old.base,post.loc p,room p false,room p true] ∧
      ∀k : Reg,k∉[62,63,64] → u.reg k=t.reg k := by
  obtain ⟨nd,_,out,_⟩ := post.retirement_layout legal old slots_ apart private_
  obtain ⟨id,source,pay⟩ := post.retiring
  have zero := slot_word slots_ false
  have resident : room p false∈t.heap.keys :=
    zero.elim (fun h => Retained.read_live (post.privateRows _ (private_ false) _ _ h)) (fun ⟨_,h⟩ => Retained.read_live (post.privateRows _ (private_ false) _ _ h))
  exact Rooms.retire_rooms d t (post.loc p) post.guards.old _ _ id out source pay (post.privateRows _ (private_ true) _ _ slots_.second) resident nd

end DCH.Merger.Physical.PaperReplace
