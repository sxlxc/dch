module

public import DCH.Merger.Machine.ClippedMarkRenewal
import Mathlib.Tactic

/-! The entire marked source archive after Apply Shortcuts. Exterior
records retain their identities, the two true guards retain exactly their
old strict owner, and the fresh packet receives the new physical records.
The archive reaches every occurrence through its public locator. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

theorem marked_sources {S V U H} (c : ApplyShortcuts.Cursor) (L : List Point) (rep : ApplyShortcuts.Rep S V H c.chain)
    (edit : (c.view L).Valid V U) (shrinks : upperClosure U⊆upperClosure V) {m : MarkedVertex}
    (member : m∈(apply c L).chain) : m∈c.chain ∨ ∃q∈L,m=(c.owners L).mark q := by
  change m∈c.before++(c.view L).patch.map (c.owners L).mark++c.after at member
  rcases List.mem_append.mp member with h|a
  · rcases List.mem_append.mp h with b|mid
    · exact .inl (by simp [ApplyShortcuts.Cursor.chain,b])
    · obtain ⟨q,mem,rfl⟩ := List.mem_map.mp mid
      have valid := (c.owners L).mark_valid (c.correct L rep) edit shrinks rep.separate q mem
      have same (z : MarkedVertex) (in_ : z∈c.chain) (point : z.p=q) : (c.owners L).mark q=z := by
        have eq : ((c.owners L).mark q).owner=z.owner := Option.ext (fun k => by rw [valid,rep.owners z in_];simp only [point,AnchorOwners.mark])
        cases z;exact congrArg₂ MarkedVertex.mk point.symm eq
      simp only [SpliceView.patch,ApplyShortcuts.Cursor.view,List.mem_append,Option.mem_toList,Option.map_eq_some_iff] at mem
      rcases mem with (⟨z,but,pt⟩|fresh)|⟨z,but,pt⟩
      · have was : z∈c.chain := by simp [ApplyShortcuts.Cursor.chain,but]
        exact .inl (same z was pt ▸ was)
      · exact .inr ⟨q,fresh,rfl⟩
      · have was : z∈c.chain := by simp [ApplyShortcuts.Cursor.chain,but]
        exact .inl (same z was pt ▸ was)
  · exact .inl (by simp [ApplyShortcuts.Cursor.chain,a])

variable {was : Storage} {t v s u : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
local notation "V" => List.toFinset (Inputs.side I d)
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "U" => List.toFinset (Inputs.side (Inputs.replace I d p L) d)
variable {post : SplicePost was t I d p L dir l r A B es xs slots}

private theorem protected_slot (atlas : Capture.Atlas I (fun g => cells g A B)) {room : Point→Bool→ℕ}
    (arcs : atlas.Stored was (locate es) room) (d : Bool) (book mark : ℕ) (ptr : read was book (sourceField d)=some (.ptr mark))
    (away : mark∉footprint dir l r A B es) :
    sourceField d≠0 ∨ ∀q∈(A++B).map Cell.point,∀g,room q g≠book := by
  cases d with
  | true => exact .inl (by decide)
  | false =>
    right;intro q m g eq
    obtain ⟨c,member,rfl⟩ := List.mem_map.mp m
    obtain ⟨side,mem⟩ : ∃side : Bool,c∈cells side A B := (List.mem_append.mp member).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    have data := arcs.slots side c mem
    have field : read was (room c.point g) 0=some (.ptr mark) := eq ▸ ptr
    cases item : atlas.data c.point g with
    | none => cases Option.some.inj (field.symm.trans (data.empty _ item))
    | some entry =>
      have rd := (data.used g entry item).edit
      have id : mark=entry.facing.addr := Word.ptr.inj (Option.some.inj (field.symm.trans rd))
      have inside := Retained.side_in (atlas.members side c mem g entry item).1
      apply away
      rw [id];simp only [footprint,List.mem_cons,List.mem_append];exact .inr (.inr (.inr (.inl (.inl (List.mem_map_of_mem (f:=Cell.addr) inside)))))

private theorem old_attachment (post : SplicePost was t I d p L dir l r A B es xs slots) {prior rooms}
    (entry : BridgeEntry post prior s rooms) (frame : Frame s.heap u.heap (roomList (fun z => rooms z true) xs))
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es)
    (atlas : Capture.Atlas I (fun g => cells g A B)) (arcs : atlas.Stored was (locate es) prior)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint dir l r A B es)
    {H marks} (clipping : ApplyShortcuts.Rep S V H marks) (idx : Resident was d V H marks (locate es) (footprint dir l r A B es))
    (m : MarkedVertex) (member : m∈marks) : Nonempty (AttachedMark u.heap d (post.loc m.p) m idx.address) := by
  let row := idx.mark m member
  have vert := mem_upperChain.mp (clipping.points ▸ List.mem_map_of_mem member)
  have former : m.p∈(A++B).map Cell.point := by
    have in_ : m.p∈I.side d := (List.mem_toFinset.mp (upperVertices_subset _ vert))
    obtain ⟨z,mem,point⟩ := List.mem_map.mp (old.side_points d ▸ in_)
    exact point ▸ List.mem_map_of_mem (Retained.side_in mem)
  have origin := atlas_slots_at atlas arcs former
  have roomId := Word.ptr.inj (Option.some.inj ((idx.roots _ member).symm.trans origin.first))
  have exists_ := entry.oldRooms m.p former
  have same : rooms m.p true=idx.room m.p := ((congrFun (entry.carried m.p former) true).trans roomId.symm)
  have outside : rooms m.p true∉roomList (fun z => rooms z true) xs := by
    rintro hit;obtain ⟨c,inside,id⟩ := List.mem_map.mp hit
    have cm : c∈post.chain d := by simp [SplicePost.chain,Capture.patched,inside]
    have coord : c.point∈(post.chain false++post.chain true).map Cell.point := List.mem_map_of_mem (by
      cases d <;> first | exact List.mem_append_left _ cm | exact List.mem_append_right _ cm)
    have new_ : c.point∉(A++B).map Cell.point := by
      intro orig
      exact (post.freshHandles c inside).1 ((post.allHandles _ orig).1 ▸ Retained.read_live (old.indexed.refs _ orig).2.2.1)
    have live : rooms m.p true∈t.heap.keys := by
      rw [same,roomId]
      obtain rdn|⟨j,rd⟩ := slot_word origin true <;> exact Retained.read_live (post.privateRows _ (private_ _ former _) 0 _ (by assumption))
    apply entry.freshAway c.point coord new_ true;change rooms c.point true=rooms m.p true at id;rw [id];exact live
  have oldRow (i : ℕ) (inside : i∈row.rows) (f : Fin 9) {w} (h : read was i f=some w) :
      read t.heap i f=some w := post.privateRows _ (idx.privateMarks _ member _ inside) _ _ h
  have col_ := oldRow row.record (by simp [row,Mark.rows]) 0 row.column
  have noScalar (q) (m_ : q∈(A++B).map Cell.point) (g : Bool) : prior q g≠row.record := by
    intro e;rcases slot_word (atlas_slots_at atlas arcs m_) g with h|⟨j,h⟩ <;>
      cases Option.some.inj ((e ▸ h).symm.trans row.column)
  have protect {i f w} (rd : read t.heap i f=some w) (h8 : f≠8) (h7 : f≠7)
      (no : f≠0 ∨ ∀q∈(A++B).map Cell.point,∀g,prior q g≠i) : read u.heap i f=some w :=
    frame.read (.inr h8) ((entry.foreign _ (Retained.read_live rd) _ h7 no).trans rd)
  have entry_ := oldRow row.book (by simp [row,Mark.rows]) _ row.entry
  have rec_ : row.record∉footprint dir l r A B es := idx.privateMarks _ member _ (by simp [row,Mark.rows])
  have ref_ : read s.heap (rooms m.p true) 8=some (.ptr row.book) :=
    entry.readRoom m.p former true 8 (by decide) _ (roomId ▸ row.reference)
  refine ⟨⟨rooms m.p true,row.book,row.record,frame.read (.inr (by decide)) exists_.first,frame.read (.inl outside) ref_,
    protect entry_ (by cases d <;> decide) (by cases d <;> decide) (protected_slot atlas arcs d _ _ row.entry rec_),
    protect col_ (by decide) (by decide) (.inr noScalar),protect (oldRow _ (by simp [row,Mark.rows]) _ row.owner) (by decide) (by decide) (.inl (by decide)),?_⟩⟩
  intro none_
  exact ⟨idx.loc m.p,protect (oldRow _ (by simp [row,Mark.rows]) _ (row.direct none_)) (by decide) (by decide) (.inl (by decide))⟩

theorem attachments_after (post : SplicePost was t I d p L dir l r A B es xs slots) {prior rooms}
    (entry : BridgeEntry post prior s rooms) (frame : Frame s.heap u.heap (roomList (fun z => rooms z true) xs))
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es) (legal : LegalReplace I d p L)
    (atlas : Capture.Atlas I (fun g => cells g A B)) (arcs : atlas.Stored was (locate es) prior)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,prior q g∉footprint dir l r A B es)
    {H} (c : ApplyShortcuts.Cursor) (view : c.view L=post.view) (rep : ApplyShortcuts.Rep S V H c.chain)
    (idx : Resident was d V H c.chain (locate es) (footprint dir l r A B es))
    (ks : List Occurrence) (shells : ks.map Occurrence.shell=xs) (path : Stream d u.heap (word post.guards.after_.head?) ks)
    (roots : ∀q∈ks,q.handle=post.loc q.shell.point ∧ q.room=rooms q.shell.point true)
    (fresh : ∀q∈ks,let m := (c.owners L).mark q.shell.point
      read u.heap q.record 0=some (.scalar m.p.1) ∧ read u.heap q.record 1=some (name (m.owner.map idx.address)) ∧
      ∃j,read u.heap q.record 2=some (.ptr j)) :
    ∀m∈(apply c L).chain,Nonempty (AttachedMark u.heap d (post.loc m.p) m idx.address) := by
  have stored {zs : List Occurrence} (all_ : Stream d u.heap (word post.guards.after_.head?) zs) :
      ∀z∈zs,∃w,z.Stored d u.heap w := by
    induction zs with
    | nil => simp
    | cons z zs ih =>
      intro q qm
      rcases List.mem_cons.mp qm with rfl|m
      · exact ⟨_,all_.1⟩
      · exact ih all_.2 q m
  intro m mem
  rcases marked_sources c L rep (view ▸ post.valid) legal.shrinking mem with prev|⟨z,zm,rfl⟩
  · exact old_attachment post entry frame old atlas arcs private_ rep idx m prev
  · obtain ⟨cell,cm,rfl⟩ := List.mem_map.mp (post.packetPoints ▸ zm)
    obtain ⟨q,in_,rfl⟩ := List.mem_map.mp (shells ▸ cm)
    obtain ⟨_,data⟩ := stored path q in_
    obtain ⟨x,own,direct⟩ := fresh q in_
    exact ⟨⟨q.room,q.book,q.record,(roots q in_).1 ▸ data.room,data.book,data.offset,x,own,fun _ => direct⟩⟩

end DCH.Merger.Physical.PaperReplace.ClippedLookup
