module

public import DCH.Merger.Machine.ReplaceGapFrame

/-! Restore incoming public pointers on the heap produced by the gap
search. Every possible required mixed edge is the unique gap. Hidden
old handles retain their null predecessor until they first become visible. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch
open scoped Classical

def HiddenClear (h : Storage) (I : Inputs) (loc : Point→ℕ) :=
  ∀q∈I.points,q∉I.visible → read h (loc q) 5=some .nil

theorem incoming_congr {I : Inputs} {h : Storage} {loc key : Point→ℕ} (inc : Incoming h I loc)
    (same : ∀q∈I.visible,key q=loc q) : Incoming h I key := by
  intro q hq
  obtain ⟨b,rd,geom⟩ := inc q hq
  refine ⟨b,?_,geom⟩
  rw [same q hq,rd]
  cases b with
  | none => rfl
  | some a => simp only [Publish.encode,Option.map_some,Option.getD_some,same a (mem_upperChain.mpr ((geom a).mp rfl).1.1)]

variable {was : Storage} {t v u : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {dir l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L dir l r A B es xs slots} {prior room : Point→Bool→ℕ}

theorem SplicePost.coord_of_point (post : SplicePost was t I d p L dir l r A B es xs slots)
    {q} (m : q∈(I.replace d p L).points) : q∈(post.chain false++post.chain true).map Cell.point := by
  obtain ⟨_,_,next⟩ := post.staged
  simpa [Inputs.points,←next.left,←next.right,SplicePost.chain] using m

theorem BridgeEntry.unmarked (ent : BridgeEntry post prior v room)
    (hidden : HiddenClear was I (locate es)) {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es)
    {q} (mem : q∈(I.replace d p L).points) (unseen : q∉I.visible) : read v.heap (post.loc q) 5=some .nil := by
  have m := post.coord_of_point mem
  rw [ent.active _ (active_cases.mpr (.inr (.inr (.inr (List.mem_map_of_mem m))))) _ (by decide)]
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp m
  have either := (List.mem_append.mp hc).elim (fun z => post.old_or_packet (g:=false) z) (fun z => post.old_or_packet (g:=true) z)
  rcases either with former|fresh
  · have prev : c.point∈I.points := by simpa [Inputs.points,←old.left,←old.right] using List.mem_map_of_mem (f:=Cell.point) former
    exact ((post.allHandles _ (List.mem_map_of_mem former)).2 5).trans (hidden _ prev unseen)
  · exact post.freshLinks c fresh 5 (by decide)

theorem BridgeEntry.gap_writes (ent : BridgeEntry post prior v room) {k : Storage} {job}
    (out : GapResult ent.gapContext I (I.replace d p L) post.guards.right (resetGuard v.heap post.loc post.guards.right) k job) :
    ∀i,read k i 5=read (installSparse v.heap post.loc post.guards.right (job.map ExecutedSearch.finish).toList) i 5 := by
  intro i
  cases job with
  | none =>
    have same : k=resetGuard v.heap post.loc post.guards.right := by
      by_cases present : ∃e,gapPartner (I.replace d p L) e
      · obtain ⟨e,ge⟩ := present
        obtain ⟨_,g,a,b,_,_,_,h⟩ := out.2.2 e ge
        exact h.1
      · exact (out.2.1 (not_exists.mp present)).1
    rw [same];rfl
  | some w =>
    have g := (out.1 w rfl).1
    obtain ⟨_,rev,a,b,_,_,_,h⟩ := out.2.2 _ g
    simp only [Option.isSome_some,true_or,ite_true] at h
    obtain ⟨x,y,_,_,_,_,_,_,eq⟩ := h.slots
    rw [eq]
    simp only [ite_true,Data.paint]
    iterate 6 rw [CrossingRoute.outside_write (by rintro ⟨_,h⟩;norm_num at h)]
    rfl

theorem BridgeEntry.route_writes (ent : BridgeEntry post prior v room)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (dis : exclusive (I.replace d p L))
    (prev : Incoming was I (locate es)) (hidden : HiddenClear was I (locate es)) (edges : List (Point×Point))
    (rows : ∀{q},q∈(I.replace d p L).points →
      read u.heap (post.loc q) 5=read (installSparse v.heap post.loc post.guards.right edges) (post.loc q) 5)
    (scheduled : ∀e,e∈edges ↔ Needed I (I.replace d p L) post.guards.right e) :
    Incoming u.heap (I.replace d p L) post.loc ∧ HiddenClear u.heap (I.replace d p L) post.loc := by
  let J := I.replace d p L
  have ap {q} (mq : q∈J.points) : post.loc q∈activeRows dir l r (post.chain false) (post.chain true) post.loc := active_cases.mpr (Or.inr (Or.inr (Or.inr (List.mem_map_of_mem (f:=post.loc) (post.coord_of_point mq)))))
  have frame := SourceFrame.of_rows ent.active
  obtain ⟨m,hh,st⟩ := post.staged
  have rep := SourceFrame.staged st (hh ▸ frame)
  have alive {q} (mq : q∈J.visible) := Retained.read_live (rep.refs _ (post.coord_of_vertex (mem_upperChain.mp mq))).2.2.1
  have inj : Set.InjOn post.loc (upperVertices J.points) := fun _ a _ b => st.unique _ (post.coord_of_vertex a) _ (post.coord_of_vertex b)
  have kept {q} (m : q∈J.visible) (away : q∉editedEnds I J post.guards.right) : read v.heap (post.loc q) 5=read was (post.loc q) 5 := by
    have was_ : q∈I.visible := by
      by_contra miss;exact away (List.mem_append_left _ (List.mem_filter.mpr ⟨m,by simpa using miss⟩))
    have former := ready_visible_coord old was_
    rw [ent.active _ (ap (upperVertices_subset _ (mem_upperChain.mp m))) _ (by decide),(post.allHandles q former).2 5,post.stable q was_]
  have inc := sparse_incoming legal gone post.guards.publicCut dis was v.heap post.loc (incoming_congr prev post.stable)
    inj (fun _ m => alive m) (fun _ m h => kept m h) (fun _ m => ent.unmarked hidden old
      (upperVertices_subset _ (mem_upperChain.mp (List.mem_filter.mp m).1)) (by simpa using (List.mem_filter.mp m).2)) edges scheduled
  constructor
  · intro q m;obtain ⟨b,rd,g⟩ := inc q m;exact ⟨b,(rows (upperVertices_subset _ (mem_upperChain.mp m))).trans rd,g⟩
  · intro q m unseen
    have before : q∉I.visible := fun was_ => unseen (mem_upperChain.mpr (upperVertex_persists legal.union_shrinks (mem_upperChain.mp was_) m))
    have key {z} (vz : z∈J.visible) : post.loc z≠post.loc q := fun eq =>
      unseen ((st.unique _ (post.coord_of_vertex (mem_upperChain.mp vz)) _ (post.coord_of_point m) eq) ▸ vz)
    have now := JoinDelete.chain_splice gone legal.union_shrinks (fun a ha ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp ha)) ne) post.guards.publicCut
    change J.visible=post.guards.left++I.report J++post.guards.right at now
    have guardFree : post.loc q∉post.guards.right.head?.map post.loc := by
      rintro hit;obtain ⟨z,h,eq⟩ := Option.mem_map.mp hit
      apply key (now ▸ List.mem_append_right _ (List.mem_of_head? h)) eq
    rw [rows m,installSparse,writes_miss _ (fun e h => key (mem_upperChain.mpr ((scheduled e).mp h).2.1.2.1))]
    exact (Edit.read_same _ _ _ _ (.inl guardFree)).trans (ent.unmarked hidden old m before)

theorem BridgeEntry.gap_routing (ent : BridgeEntry post prior v room)
    {regs : Fin 10→Word} (old : Ready ⟨regs,was⟩ I dir l r A B es) (legal : LegalReplace I d p L)
    (gone : p∉(I.replace d p L).points) (gp : GeneralPosition (I.replace d p L).points) (dis : exclusive (I.replace d p L))
    (noEvents : (I.replace d p L).eventSet=∅) (prev : Incoming was I (locate es)) (hidden : HiddenClear was I (locate es))
    {k : Storage} {job} (out : GapResult ent.gapContext I (I.replace d p L) post.guards.right (resetGuard v.heap post.loc post.guards.right) k job)
    (heap : u.heap=eraseAll k (bankIds post.bank)) :
    Incoming u.heap (I.replace d p L) post.loc ∧ HiddenClear u.heap (I.replace d p L) post.loc := by
  let J := I.replace d p L
  let edges := (job.map ExecutedSearch.finish).toList
  have ap {q} (mq : q∈J.points) : post.loc q∈activeRows dir l r (post.chain false) (post.chain true) post.loc := active_cases.mpr (Or.inr (Or.inr (Or.inr (List.mem_map_of_mem (f:=post.loc) (post.coord_of_point mq)))))
  have rows {q} (mq : q∈J.points) :
      read u.heap (post.loc q) 5=read (installSparse v.heap post.loc post.guards.right edges) (post.loc q) 5 := by
    rw [heap];simp only [FingerTree.Code.read,eraseAll_lookup,post.bank_away old _ (ap mq),ite_false];exact ent.gap_writes out _
  have scheduled (e) : e∈edges ↔ Needed I J post.guards.right e := by
    constructor
    · intro m
      obtain ⟨w,hit,rfl⟩ := Option.mem_map.mp (Option.mem_toList.mp m)
      exact (out.1 w hit).2.2.1
    · intro need
      have g := gap_old_or_event legal.result gp dis need.2.1 (needed_mixed dis need) noEvents
      obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp ((out.2.2 e g).1.mpr need)
      exact Option.mem_toList.mpr (Option.mem_map.mpr ⟨w,hit,gap_partner_unique (out.1 w hit).1 g⟩)
  exact ent.route_writes old legal gone dis prev hidden edges (fun h => rows h) scheduled

end DCH.Merger.Physical.PaperReplace
