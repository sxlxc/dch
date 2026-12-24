module

public import DCH.Merger.Machine.ClippedMarkArchive
import Mathlib.Tactic

/-! Carry the saved certificate and bridge entry through the read-only
shortcut anchor lookup. Only its private high registers change, so the
same represented source splice can immediately initialize the new rooms. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

variable {was : Storage} {t : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
local notation "V" => List.toFinset (Inputs.side I d)
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "U" => List.toFinset (Inputs.side (Inputs.replace I d p L) d)

def keepPostLow (post : SplicePost was t I d p L dir l r A B es xs slots) (v : Mem) (heap : v.heap=t.heap)
    (regs : ∀j : Reg,j.val<100 → v.reg j=t.reg j) : SplicePost was v I d p L dir l r A B es xs slots where
  guards := post.guards
  view := post.view
  old := post.old
  fresh := post.fresh
  valid := post.valid
  seeds := post.seeds
  bank := post.bank
  loc := post.loc
  ports := by
    simpa only [regs 1 (by decide),regs 3 (by decide),regs 7 (by decide),regs 8 (by decide),regs 50 (by decide),regs 51 (by decide),
      regs 16 (by decide),regs 17 (by decide),regs 19 (by decide),regs 5 (by decide),regs 2 (by decide)] using post.ports
  rows := fun g => let s := post.rows g
    ⟨s.fits,s.live,s.sep,fun f => heap ▸ s.rows f,fun f => (regs (headReg g f) (by cases g <;> cases f <;> decide)).trans (s.heads f)⟩
  pairs := post.pairs
  stable := post.stable
  staged := heap ▸ post.staged
  reclaimed := heap ▸ post.reclaimed
  fields := heap ▸ post.fields
  privateRows := heap ▸ post.privateRows
  navigation := heap ▸ post.navigation
  neighbors := post.neighbors
  packetHead := (regs 29 (by decide)).trans post.packetHead
  packetPoints := post.packetPoints
  oldRoom := by obtain ⟨i,f,g⟩ := post.oldRoom;exact ⟨i,f,(regs 49 (by decide)).trans g⟩
  bypasses := post.bypasses
  oldPublic := heap ▸ post.oldPublic
  retiring := by simpa only [regs 0 (by decide),heap] using post.retiring
  captured := fun r raw h g => (regs (Capture.reg g) (by cases g <;> decide)).trans (post.captured r raw h g)
  allHandles := heap ▸ post.allHandles
  freshHandles := post.freshHandles
  packetOutsideBank := post.packetOutsideBank
  packetFresh := post.packetFresh
  freshLinks := heap ▸ post.freshLinks
  detached := heap ▸ post.detached
  retainedHandles := heap ▸ post.retainedHandles
  master := heap ▸ post.master
  retainedNavigation := heap ▸ post.retainedNavigation
  oldSources := heap ▸ post.oldSources

def keepPost (post : SplicePost was t I d p L dir l r A B es xs slots) (v : Mem) (heap : v.heap=t.heap)
    (regs : ∀j : Reg,j.val<150 → v.reg j=t.reg j) : SplicePost was v I d p L dir l r A B es xs slots :=
  keepPostLow post v heap (fun j low => regs j (by omega))

theorem candidate_source (c : ApplyShortcuts.Cursor) (L : List Point) (k : Shortcut) (mem : k∈(c.owners L).candidates) :
    ∃m∈c.chain,m.owner=some k := by
  have center : c.center∈c.chain := by simp [ApplyShortcuts.Cursor.chain]
  have inLeft : c.left.getD c.center∈c.chain := by cases h : c.left <;> simp [ApplyShortcuts.Cursor.chain,h]
  have inRight : c.right.getD c.center∈c.chain := by cases h : c.right <;> simp [ApplyShortcuts.Cursor.chain,h]
  simp only [SpliceView.AnchorOwners.candidates,ApplyShortcuts.Cursor.owners,List.mem_append,Option.mem_toList] at mem
  rcases mem with (l|m)|r
  · exact ⟨_,inLeft,l⟩
  · exact ⟨_,center,m⟩
  · exact ⟨_,inRight,r⟩

theorem equations_staged (post : SplicePost was t I d p L dir l r A B es xs slots)
    (c : ApplyShortcuts.Cursor) {H : Finset Shortcut} (idx : Resident was d V H c.chain (locate es) (footprint dir l r A B es))
    (rep : ApplyShortcuts.Rep S V H c.chain) (equations : ∀k∈H,Equation was idx.address k) :
    ∀k∈(c.owners L).candidates,Equation t.heap idx.address k := by
  intro k mem
  obtain ⟨m,stored,own⟩ := candidate_source c L k mem
  have orig := equations k ((rep.owners m stored k).mp own).1
  have priv := idx.privateMarks m stored (idx.address k) (List.mem_append_right _ (List.mem_map_of_mem (Option.mem_toList.mpr own)))
  exact ⟨post.privateRows _ priv 0 _ orig.slope,post.privateRows _ priv 4 _ orig.intercept,post.privateRows _ priv 5 _ orig.denom⟩

def prepareMarks (d : Bool) : Routine R F := .seq 5 ((readAnchors d).code 5) prepareBridges

theorem prepare_marks (post : SplicePost was t I d p L dir l r A B es xs slots) {regs : Fin 10→Word}
    (old : Ready ⟨regs,was⟩ I dir l r A B es)
    (atlas : Capture.Atlas I (fun g => cells g A B)) {room : Point→Bool→ℕ} (arcs : atlas.Stored was (locate es) room)
    (private_ : ∀q∈(A++B).map Cell.point,∀f,room q f∉footprint dir l r A B es)
    (uniq : ∀q∈(A++B).map Cell.point,∀z∈(A++B).map Cell.point,∀f g,room q f=room z g → q=z ∧ f=g)
    (c : ApplyShortcuts.Cursor) (view : c.view L=post.view) {H : Finset Shortcut}
    (idx : Resident was d V H c.chain (locate es) (footprint dir l r A B es)) :
    ∃ (v : Mem) (u : Mem) (room' : Point→Bool→ℕ) (heap : v.heap=t.heap) (regs : ∀j : Reg,j.val<150 → v.reg j=t.reg j),
      (prepareMarks d).Runs t u ((readAnchors d).cost+1+Capture.purge.cost+22*L.length+8) (t.size+2*L.length) ∧
      Nonempty (BridgeEntry (keepPost post v heap regs) room u room') ∧
      CutMarks was u.heap A B p (atlas.data p) room room' ∧ ready u (c.owners L) idx.address := by
  obtain ⟨v,anchors,heap,ports,frame⟩ := read_anchors post c view idx
  have low (j : Reg) (below : j.val<150) : v.reg j=t.reg j := frame j (by
    intro mem;simp only [List.mem_cons,List.not_mem_nil,or_false] at mem;rcases mem with rfl|rfl|rfl <;> contradiction)
  let next := keepPost post v heap low
  obtain ⟨u,room',stage,⟨entry⟩,changes⟩ := next.prepare_bridges old atlas arcs private_ uniq
  have size : v.size=t.size := congrArg (fun h => h.keys.card) heap
  have joined := Routine.seq_runs 5 anchors stage
  exact ⟨v,u,room',heap,low,joined.mono (by omega) (by omega),⟨entry⟩,changes,
    (entry.ports 160 (by decide)).trans ports.1,(entry.ports 161 (by decide)).trans ports.2.1,
    (entry.ports 162 (by decide)).trans ports.2.2.1,(entry.ports 5 (by decide)).trans ports.2.2.2⟩

def startMarks (d : Bool) : Routine R F := .seq 5 (prepareMarks d) (renewPacket d)

/-- The staged machine can enumerate edges directly from the two source
guards and replacement head. Both the geometric owners and their endpoint
payloads refer to this same heap. -/
structure WindowInput (u : Mem) (d : Bool) (chain : List Cell) (marks : List MarkedVertex)
    (candidates : List Shortcut) (addr : Shortcut→ℕ) (left fresh right : Word) : Prop where
  guardLeft : u.reg 7=left
  freshHead : u.reg 29=fresh
  guardRight : u.reg 8=right
  null : u.reg 5=.nil
  zero : u.reg 19=.scalar 0
  forward : Links u.heap 1 (chain.map Cell.addr) .nil
  unique : (chain.map Cell.addr).Nodup
  endpoints : ∀a∈chain,∀m∈marks,a.point=m.p → Nonempty (EdgeEnd u.heap d a m addr)
  equations : ∀k∈candidates,Equation u.heap addr k

private theorem Frame.forward {h k rooms} (frame : Frame h k rooms) {ids : List ℕ} {stop : Word}
    (links : Links h 1 ids stop) : Links k 1 ids stop := by
  induction ids with
  | nil => trivial
  | cons i ids ih => exact ⟨frame.read (.inr (by decide)) links.1,ih links.2⟩

/-- Source staging may clear incident bridge slots and install navigation
records. The old numerical samples and the clipped nearest-neighbor links
survive on their private rows. -/
structure MarkFrame (s t : Mem) : Prop where
  ports : ∀i : Reg,i.val<150 → i∉[0,32,33,34,35,36,37] → t.reg i=s.reg i
  read : ∀i f w,f∉([0,7,8] : List (Fin 9)) → read s.heap i f=some w → read t.heap i f=some w

/-- The splice and the room preparation are actual intermediate states of
the marking pass. The frame preserves every old field except the fresh
room pointers written by the packet loop. -/
structure Prepared (post : SplicePost was t I d p L dir l r A B es xs slots)
    (room : Point→Bool→ℕ) (atlas : Capture.Atlas I (fun g => cells g A B)) (u : Mem) where
  saved : Mem
  heap : saved.heap=t.heap
  low : ∀i : Reg,i.val<100 → saved.reg i=t.reg i
  marked : Mem
  rooms : Point→Bool→ℕ
  entry : BridgeEntry (keepPostLow post saved heap low) room marked rooms
  cut : CutMarks was marked.heap A B p (atlas.data p) room rooms
  frame : Frame marked.heap u.heap (roomList (fun q => rooms q true) xs)
  held : ∀i : Reg,i.val<150 → u.reg i=marked.reg i

/-- Recover the marked cursor from the old source representation, read its
three owner candidates, open the fresh bridge rooms and fill each original
packet occurrence with its geometrically correct retained owner. -/
theorem stage_marks (post : SplicePost was t I d p L dir l r A B es xs slots) {registers : Fin 10→Word}
    (old : Ready ⟨registers,was⟩ I dir l r A B es) (legal : LegalReplace I d p L)
    (atlas : Capture.Atlas I (fun g => cells g A B)) {room : Point→Bool→ℕ} (arcs : atlas.Stored was (locate es) room)
    (private_ : ∀q∈(A++B).map Cell.point,∀g,room q g∉footprint dir l r A B es)
    (uniq : ∀q∈(A++B).map Cell.point,∀z∈(A++B).map Cell.point,∀f g,room q f=room z g → q=z ∧ f=g)
    {H : Finset Shortcut} (marks : List MarkedVertex) (rep : ApplyShortcuts.Rep S V H marks)
    (idx : Resident was d V H marks (locate es) (footprint dir l r A B es)) (equations : ∀k∈H,Equation was idx.address k) :
    ∃c : ApplyShortcuts.Cursor,c.chain=marks ∧ c.view L=post.view ∧
      let changed := apply c L
      let live := retain H changed.discard
      ∃ (u : Mem) (ks : List Occurrence),(startMarks d).Runs t u
        ((49+perMark d+perProjection d)*L.length+(readAnchors d).cost+Capture.purge.cost+41) (t.size+5*L.length) ∧
        u.size=t.size+5*L.length ∧ ks.map Occurrence.shell=xs ∧ ApplyShortcuts.Rep S U live changed.chain ∧
        WindowInput u d (post.chain d) changed.chain (c.owners L).candidates idx.address
          (word post.guards.before.getLast?) (head xs) (word post.guards.after_.head?) ∧ MarkFrame t u ∧
        Nonempty (Prepared post room atlas u) ∧ (∀m∈changed.chain,Nonempty (AttachedMark u.heap d (post.loc m.p) m idx.address)) ∧
        ∀q∈ks,let m := (c.owners L).mark q.shell.point
          m∈changed.window ∧ m.Valid live ∧ read u.heap q.record 0=some (.scalar q.shell.point.1) ∧
          read u.heap q.record 1=some (name (m.owner.map idx.address)) ∧ read u.heap q.record 2=some (.ptr q.vertex) ∧ Sample u.heap q.vertex m.project := by
  obtain ⟨c,shape,view⟩ := cursor_of_view marks post.view (rep.points.trans post.valid.before.canonical.symm)
  rw [post.fresh] at view
  subst marks
  have equations' := equations_staged post c idx rep equations
  obtain ⟨v,w,rooms,heap,regs,first,⟨entry⟩,cut,anchors⟩ := prepare_marks post old atlas arcs private_ uniq c view idx
  let next := keepPost post v heap regs
  have valid (k) (h : k∈(c.owners L).candidates) : Equation w.heap idx.address k := by
    let i := idx.address k
    have eq : Equation v.heap idx.address k := heap ▸ equations' k h
    have at_ (q) (m : q∈(A++B).map Cell.point) (g : Bool) : room q g≠i := by
      intro collision
      have slot := slot_word (atlas_slots_at atlas arcs m) g
      have keep (w : Word) (r : read was (room q g) 0=some w) : read v.heap i 0=some w :=
        heap ▸ collision ▸ post.privateRows _ (private_ q m g) 0 _ r
      rcases slot with empty|⟨j,ptr⟩
      · cases Option.some.inj ((keep _ empty).symm.trans eq.slope)
      · cases Option.some.inj ((keep _ ptr).symm.trans eq.slope)
    exact ⟨(entry.foreign i (Retained.read_live eq.slope) 0 (by decide) (.inr at_)).trans eq.slope,
      (entry.foreign i (Retained.read_live eq.intercept) 4 (by decide) (.inl (by decide))).trans eq.intercept,
      (entry.foreign i (Retained.read_live eq.denom) 5 (by decide) (.inl (by decide))).trans eq.denom⟩
  obtain ⟨u,ks,second,size,packet,geometry,frame,path,renewRegs,roots,wrote⟩ :=
    renew_fresh_marks entry old legal c view rep idx.address anchors valid
  have firstSize : w.size=t.size+2*L.length := entry.size.trans (congrArg (fun s => s.keys.card+2*L.length) heap)
  have full := Routine.seq_runs 5 first second
  have attachments := attachments_after next entry frame old legal atlas arcs private_ c view rep idx ks packet path roots (fun q m =>
      ⟨(wrote q m).2.2.1,(wrote q m).2.2.2.1,q.vertex,(wrote q m).2.2.2.2.1⟩)
  have port (i : Reg) (h : i.val<150) (clear : i∉[0,32,33,34,35,36,37]) : u.reg i=t.reg i :=
    (renewRegs i h).trans ((entry.ports i clear).trans (regs i h))
  refine ⟨c,rfl,view,u,ks,full.mono (by simp only [Nat.add_mul];omega) (by omega),by omega,packet,geometry,?_,⟨port,?_⟩,
    ⟨⟨v,heap,fun j low => regs j (by omega),w,rooms,entry,cut,frame,renewRegs⟩⟩,attachments,wrote⟩
  rotate_left
  · intro i f value safe read_
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
    have rd : read v.heap i f=some value := heap ▸ read_
    exact frame.read (.inr safe.2.2) ((entry.foreign i (Retained.read_live rd) f safe.2.1 (.inl safe.1)).trans rd)
  refine ⟨(port 7 (by decide) (by decide)).trans post.ports.2.2.1,
    (port 29 (by decide) (by decide)).trans post.packetHead,(port 8 (by decide) (by decide)).trans post.ports.2.2.2.1,
    (port 5 (by decide) (by decide)).trans post.ports.2.2.2.2.2.2.2.2.2.1,
    (port 19 (by decide) (by decide)).trans post.ports.2.2.2.2.2.2.2.2.1,frame.forward (entry.scene.sources d).forward.2,(List.nodup_cons.mp (entry.scene.sources d).unique).2,?_,?_⟩
  · intro a am m mm eq
    obtain ⟨at_⟩ := attachments m mm
    have payload := Chain.hasPayload (entry.scene.sources d).cells am
    obtain ⟨row,lk,x,y⟩ := payload.2
    refine ⟨⟨eq,⟨frame.read (.inr (by decide)) payload.1,base_copy ⟨row,lk,x,y⟩ ?_⟩,next.loc m.p,
      eq ▸ frame.read (.inr (by decide)) (entry.scene.back d a am),at_⟩⟩
    intro f field
    exact frame.2 _ (Finmap.mem_of_lookup_eq_some lk) _ (.inr (by rcases field with rfl|rfl <;> decide))
  · intro k mem
    have eq := valid k mem
    exact ⟨frame.read (.inr (by decide)) eq.slope,frame.read (.inr (by decide)) eq.intercept,frame.read (.inr (by decide)) eq.denom⟩

end DCH.Merger.Physical.PaperReplace.ClippedLookup
