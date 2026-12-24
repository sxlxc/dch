module

public import DCH.Merger.Machine.ClippedProjectionPacket
import Mathlib.Tactic

/-! Materialize the numerical Apply Shortcuts owner for every fresh
occurrence. The second pass reopens the real packet rather than receiving
the allocated navigation handles as input. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

def fillBirths (d : Bool) : Routine R F := .seq 5 (birthsInit.code 5) (paintLoop d)
def renewPacket (d : Bool) : Routine R F := .seq 5 (births d) (.seq 5 (fillBirths d) (projectPacket d))

variable {was : Storage} {s t : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L dir l r A B es xs slots} {room room' : Point→Bool→ℕ}
local notation "V" => List.toFinset (Inputs.side I d)
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "U" => List.toFinset (Inputs.side (Inputs.replace I d p L) d)

theorem renew_fresh_marks (entry : BridgeEntry post room s room') {regs : Fin 10→Word}
    (old : Ready ⟨regs,was⟩ I dir l r A B es) (legal : LegalReplace I d p L)
    {H : Finset Shortcut} (c : ApplyShortcuts.Cursor) (view : c.view L=post.view)
    (rep : ApplyShortcuts.Rep S V H c.chain) (addr : Shortcut→ℕ) (anchors : ready s (c.owners L) addr)
    (eqs : ∀k∈(c.owners L).candidates,Equation s.heap addr k) :
    let marks := ApplyShortcuts.apply c L
    let active := retain H marks.discard
    ∃ (u : Mem) (ks : List Occurrence),(renewPacket d).Runs s u ((27+perMark d+perProjection d)*L.length+31) (s.size+3*L.length) ∧
      u.size=s.size+3*L.length ∧ ks.map Occurrence.shell=xs ∧ ApplyShortcuts.Rep S U active marks.chain ∧
      Frame s.heap u.heap (roomList (fun z => room' z true) xs) ∧
      Stream d u.heap (word post.guards.after_.head?) ks ∧ (∀j : Reg,j.val<150 → u.reg j=s.reg j) ∧ (∀q∈ks,q.handle=post.loc q.shell.point ∧ q.room=room' q.shell.point true) ∧
      ∀q∈ks,let m := (c.owners L).mark q.shell.point
        m∈marks.window ∧ m.Valid active ∧
        read u.heap q.record 0=some (.scalar q.shell.point.1) ∧ read u.heap q.record 1=some (name (m.owner.map addr)) ∧
        read u.heap q.record 2=some (.ptr q.vertex) ∧ Sample u.heap q.vertex m.project := by
  let stop := word post.guards.after_.head?
  obtain ⟨v,ks,first,sz,src,path,frame,distinct,vertices,names,stable⟩ := births_packet entry old
  let target : Set ℕ := {i | i∈ks.map Occurrence.record}
  have outside {i} (live : i∈s.heap.keys) : i∉target := by
    intro hit
    obtain ⟨z,m,e⟩ := List.mem_map.mp hit
    exact (names z m).2.2.2.1 (e ▸ live)
  have inChain {q : Occurrence} (m : q∈ks) : q.shell∈post.chain d := by
    have cell : q.shell∈xs := src ▸ List.mem_map_of_mem m
    simp only [SplicePost.chain,Capture.patched,ite_true,List.mem_append]
    tauto
  have private_ (q) (m : q∈ks) (i) (hi : i∈q.reads) : i∉target := by
    obtain ⟨hd,rm,book,_,_,_⟩ := names q m
    have member := inChain m
    obtain ⟨payload,row,lk,_,_⟩ := Chain.hasPayload (entry.scene.sources d).cells member
    simp only [Occurrence.reads,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact outside (Retained.read_live payload)
    · exact outside (Finmap.mem_of_lookup_eq_some lk)
    · exact outside (hd ▸ entry.scene.alive d _ member)
    · exact outside (rm ▸ (entry.scene.slots d _ member).resident true)
    · exact book
  let b := opened v stop xs
  have arg : v.reg 29=head xs := (stable _ (by decide)).trans ((entry.ports _ (by decide)).trans post.packetHead)
  have end_ : v.reg 8=stop := (stable _ (by decide)).trans ((entry.ports _ (by decide)).trans post.ports.2.2.2.1)
  have nul : v.reg 5=.nil := (stable _ (by decide)).trans anchors.2.2.2
  have init := births_init v xs stop arg end_ nul
  have regs (i : Reg) (m : i∉birthScratch) : b.reg i=s.reg i := (opened_frame v stop xs i m).trans (stable i m)
  have get : ready b (c.owners L) addr := ⟨(regs _ (by decide)).trans anchors.1,(regs _ (by decide)).trans anchors.2.1,
    (regs _ (by decide)).trans anchors.2.2.1,(regs _ (by decide)).trans anchors.2.2.2⟩
  have models (k) (mem : k∈(c.owners L).candidates) : Equation b.heap addr k :=
    ⟨frame.read (.inr (by decide)) (eqs k mem).slope,frame.read (.inr (by decide)) (eqs k mem).intercept,
      frame.read (.inr (by decide)) (eqs k mem).denom⟩
  have arg' : b.reg 157=rowWord ks stop := by
    change Rooms.firstAt stop xs=rowWord ks stop
    rw [←src];cases ks <;> rfl
  obtain ⟨u,second,e,paint,paintRegs⟩ := paint_loop_runs b (c.owners L) addr d ks stop path target
    (fun q m => List.mem_map_of_mem m) private_ (fun k m => outside (Retained.read_live (eqs k m).slope)) models get arg' rfl
    (fun q m => stop_apart post entry q.shell (src ▸ List.mem_map_of_mem m))
    ((regs _ (by decide)).trans ((entry.ports _ (by decide)).trans post.ports.2.2.2.2.2.2.2.2.1)) rfl
  have len : ks.length=L.length := by
    have first := congrArg List.length src;have other := congrArg List.length post.packetPoints
    simp only [List.length_map] at first other;omega
  have bSize : b.size=v.size := rfl
  have uSize : u.size=b.size := congrArg Finset.card paint.keys
  have next := (apply_correct c L rep (view ▸ post.valid) legal.shrinking).1
  have alive {ds : List Occurrence} (bound : Stream d b.heap stop ds) : ∀q∈ds,q.record∈b.heap.keys := by
    induction ds with
    | nil => simp
    | cons z zs ih => intro q m;exact (List.mem_cons.mp m).elim (fun h => h ▸ bound.1.record) (ih bound.2 q)
  have writes := writeList_result (c.owners L) addr ks b.heap distinct (alive path)
  have paintedStream : Stream d u.heap stop ks := path.copy (fun q m i im f => paint.keep i f (.inl (private_ q m i im))) paint.keys
  let w := opened u stop xs
  have after (j : Reg) (b : j∉scratch) (a : j∉birthScratch) : u.reg j=s.reg j := (paintRegs j b).trans (regs j a)
  have restart := births_init u xs stop ((after 29 (by decide) (by decide)).trans ((entry.ports _ (by decide)).trans post.packetHead))
    ((after 8 (by decide) (by decide)).trans ((entry.ports _ (by decide)).trans post.ports.2.2.2.1))
    ((after 5 (by decide) (by decide)).trans anchors.2.2.2)
  have arg'' : w.reg 157=rowWord ks stop := by change Rooms.firstAt stop xs=rowWord ks stop;rw [←src];cases ks <;> rfl
  have holder (j : Reg) (b : j∉scratch) (a : j∉birthScratch) : w.reg j=s.reg j := (opened_frame u stop xs j a).trans (after j b a)
  have outsideVertex {i} (m : i∈s.heap.keys) : i∉ks.map Occurrence.vertex := by
    intro ins;obtain ⟨q,qm,eq⟩ := List.mem_map.mp ins;exact (names q qm).2.2.2.2.2.1 (eq ▸ m)
  have nextCoeff (k) (m : k∈(c.owners L).candidates) : Equation w.heap addr k := by
    have kept (f) := paint.keep (addr k) f (.inl (outside (Retained.read_live (eqs k m).slope)))
    exact ⟨(kept _).trans (models k m).slope,(kept _).trans (models k m).intercept,(kept _).trans (models k m).denom⟩
  have targetData (q) (m : q∈ks) := (names q m).2.2.2.2.2
  have changedData (q) (m : q∈ks) : read w.heap q.record 2=some (.ptr q.vertex) :=
    (paint.keep _ _ (.inr ⟨by decide,by decide⟩)).trans (targetData q m).2.2
  have values (q) (m : q∈ks) := e ▸ writes q m
  obtain ⟨last,third,finish,samples,finalRegs⟩ := project_loop w (c.owners L) addr d ks stop paintedStream vertices nextCoeff
    (fun k m => outsideVertex (Retained.read_live (eqs k m).slope))
    (fun q m => ⟨changedData q m,paint.keys ▸ (targetData q m).2.1,(values q m).2⟩)
    (fun q m => stop_apart post entry q.shell (src ▸ List.mem_map_of_mem m)) arg'' rfl
    ((holder 5 (by decide) (by decide)).trans anchors.2.2.2) ((holder 19 (by decide) (by decide)).trans
      ((entry.ports _ (by decide)).trans post.ports.2.2.2.2.2.2.2.2.1)) rfl
  have run := Routine.seq_runs 5 first (Routine.seq_runs 5 (Routine.seq_runs 5 (birthsInit.sound 5 init).1 second)
    (Routine.seq_runs 5 (birthsInit.sound 5 restart).1 third))
  have wSize : w.size=u.size := rfl
  have lastSize : last.size=w.size := congrArg Finset.card finish.1
  refine ⟨last,ks,run.mono ?_ (by omega),by omega,src,next,⟨fun _ h => finish.1 ▸ paint.keys ▸ frame.1 h,?_⟩,finish.stream paintedStream,?_,
    fun q m => ⟨(names q m).1,(names q m).2.1⟩,?_⟩
  · change 27*L.length+10+1+(7+1+(perMark d*ks.length+1)+1+(7+1+(perProjection d*ks.length+1)))≤_
    rw [len,Nat.add_mul,Nat.add_mul];omega
  · intro i live f safe
    exact (finish.2 _ _ (.inl (outsideVertex live))).trans ((paint.keep _ _ (.inl (outside live))).trans (frame.2 i live f safe))
  · intro j low
    have ne (i : Fin 192) (hi : 150 ≤ i.val) : j≠i := fun h => (low.trans_le hi).ne (congrArg Fin.val h)
    have clear : j∉projectionScratch := by
      simp only [projectionScratch,scratch,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨⟨ne _ (by decide),ne _ (by decide),ne _ (by decide),ne _ (by decide),ne _ (by decide),ne _ (by decide),
        ne _ (by decide),ne _ (by decide),ne _ (by decide)⟩,ne _ (by decide),ne _ (by decide),ne _ (by decide),ne _ (by decide),ne _ (by decide)⟩
    have birthClear : j∉birthScratch := by
      simp only [birthScratch,List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨ne _ (by decide),ne _ (by decide),ne _ (by decide),ne _ (by decide),ne _ (by decide),ne _ (by decide),ne _ (by decide)⟩
    exact (finalRegs j clear).trans (holder j (fun mem => clear (List.mem_append_left _ mem)) birthClear)
  · intro q m
    have part : q.shell.point∈L := post.packetPoints ▸ List.mem_map_of_mem (src ▸ List.mem_map_of_mem m)
    have packet : q.shell.point∈(c.view L).patch := List.mem_append_left _ (List.mem_append_right _ part)
    have fresh : (c.owners L).mark q.shell.point∈(apply c L).window := List.mem_map_of_mem packet
    exact ⟨fresh,next.owners _ (List.mem_append_left _ (List.mem_append_right _ fresh)),(finish.2 _ _ (.inr (by decide))).trans (values q m).1,
      (finish.2 _ _ (.inr (by decide))).trans (values q m).2,(finish.2 _ _ (.inr (by decide))).trans (changedData q m),samples q m⟩

end DCH.Merger.Physical.PaperReplace.ClippedLookup
