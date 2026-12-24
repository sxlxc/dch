module

public import DCH.Merger.Machine.ReplaceBatchEntry
public import DCH.Merger.Machine.ReplaceBatchReturn

/-! Finish the entry to FindBridge on the actual scheduling heap:
construct both retired lists, clear the right guard, preserve the finite
queue and derive the four ray requests from their old public partners. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

theorem BridgeEntry.SearchFrame.keep_four {ent : BridgeEntry post prior v room} {s u : Mem} (prior_ : ent.SearchFrame s)
    (keys : u.heap.keys=s.heap.keys) (reads : ∀j f,f≠4 → read u.heap j f=read s.heap j f)
    (regs : ∀k : Reg,k∉[70,71,42,46] → u.reg k=s.reg k) : ent.SearchFrame u := by
  refine ⟨fun g j m f mf => (reads j f ?_).trans (prior_.source g j m f mf),
    fun g b j m f mf => (reads j f ?_).trans (prior_.bypass g b j m f mf),
    fun q m j f mf => (reads j f ?_).trans (prior_.payloads q m j f mf),
    fun q m => let a := prior_.pair q m; ⟨(reads _ _ (by decide)).trans a.1,(reads _ _ (by decide)).trans a.2.1,
      fun g => (reads _ _ (by decide)).trans (a.2.2.1 g), fun g live => keys ▸ a.2.2.2 g live⟩,
    fun j mj => (regs j ?_).trans (prior_.ports j mj)⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mf;rcases mf with rfl|rfl|rfl|rfl <;> decide
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mf;rcases mf with rfl|rfl|rfl <;> decide
  · rcases mf with ⟨_,rfl⟩|⟨_,rfl|rfl⟩ <;> decide
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mj
    rcases mj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def enterScheduled : Routine R F := .seq 5 (retireDirectory.code 5) ((optionalWrite 3 5 5 : Code).code 5)

def BridgeEntry.scheduledContext (ent : BridgeEntry post prior v room) (old : Ray→Option RayRow)
    (lost : List Row) :=
  ent.context (retiredLists (J) old (finiteBase (labelled ((J).side (!d)).toFinset lost)) allRays)

theorem BridgeEntry.enter_scheduled (ent : BridgeEntry post prior v room)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) {extracted : Mem} {lost born}
    (delta : AddressedDelta I (J) extracted lost born (!d))
    (old now : Ray→Option RayRow) (earlier : Correct I old) (current : Correct (J) now)
    (s : Mem) (frame : ent.SearchFrame s) (dir : ℕ)
    (head_ : s.reg 42=extracted.reg 42)
    (keptLinks : ∀j∈addresses lost,read s.heap j 4=read extracted.heap j 4)
    (eventAddr : Tagged→ℕ) (unique : Set.InjOn eventAddr I.eventSet)
    (finiteId : ∀u∈labelled ((J).side (!d)).toFinset lost,u.1=eventAddr u.2)
    (rayId : ∀i,∀e∈old i,e.addr=eventAddr (directed i.2 e))
    (kept : ∀i,∀e∈now i,∀a∈choose e.point (old (false,i.2)) (old (true,i.2)),e=a)
    (fresh_ : ∀i,∀e∈now i,choose e.point (old (false,i.2)) (old (true,i.2))=none →
      ∀g,∀a∈old (g,i.2),e.addr≠a.addr)
    (partners : ∀u∈labelled ((J).side (!d)).toFinset lost,NativePartners.Linked s.heap post.loc I.left.toFinset I.right.toFinset false u.1 u.2)
    (rays : ∀i,∀e∈old i,NativePartners.Linked s.heap post.loc I.left.toFinset I.right.toFinset i.2 e.addr (directed i.2 e))
    (archived : Stamped s.heap old)
    (phys : PhysicalRays (ent.scheduledContext old lost) dir old now s) (qs : List FiniteQueue.Ticket)
    (scheduled : Scheduled (ent.scheduledContext old lost) I (J) p s qs)
    (out : ∀q∈qs,∀i,∀e∈lostRay (J) old i,q.id≠e.addr)
    (privateDir : ∀x∈post.guards.right.head?,dir≠post.loc x)
    (privateRay : ∀i,∀e∈now i,∀x g,room x g≠e.addr)
    (publicRows : ∀x∈(J).points,post.loc x∈s.heap.keys ∧ read s.heap (post.loc x) 5=read v.heap (post.loc x) 5) :
    let W := ent.scheduledContext old lost
    ∃u,enterScheduled.Runs s u 49 s.size ∧ Prepared W I (J) p u ∧ Scheduled W I (J) p u qs ∧
      PhysicalRays W dir old now u ∧ (∀i,RequestData W I (J) p u.heap i old now) ∧
      W.lo.map Cell.point=post.guards.left.getLast? ∧ W.hi.map Cell.point=post.guards.right.head? ∧
      (∀x∈(J).points,post.loc x∈u.heap.keys ∧ read u.heap (post.loc x) 5=read (resetGuard v.heap post.loc post.guards.right) (post.loc x) 5) ∧
      u.heap.keys=s.heap.keys ∧
      (∀j f, ((∀i,∀e∈lostRay (J) old i,j≠e.addr) ∨ f≠4) →
        ((∀x∈post.guards.right.head?,j≠post.loc x) ∨ f≠5) → read u.heap j f=read s.heap j f) ∧
      ∀k : Reg,k∉[70,71,42,46] → u.reg k=s.reg k := by
  let base := finiteBase (labelled ((J).side (!d)).toFinset lost)
  let queues := retiredLists (J) old base allRays
  let W := ent.context queues
  have nul := ((frame.ports 5 (by decide)).trans (ent.ports _ (by decide))).trans post.ports.2.2.2.2.2.2.2.2.2.1
  obtain ⟨t,retire,k,archive,heads,retired,regs⟩ := retire_directory s ok gp ex legal.result gp' ex' old now earlier current delta head_ keptLinks
    dir phys.table phys.port phys.regs nul post.loc eventAddr unique finiteId rayId kept fresh_ partners rays
  have pass := frame.keep_four k (fun j f neq => retired j f (.inr neq)) regs
  obtain ⟨reset,ready,left,right⟩ := ent.open_batch t queues pass archive heads
  let u : Mem := {t with heap:=resetGuard t.heap post.loc post.guards.right}
  have eqKeys : u.heap.keys=t.heap.keys := Edit.keys ..
  have finalKeys := eqKeys.trans k
  have after (j : ℕ) (f : Fin 9) (first_ : (∀i,∀e∈lostRay (J) old i,j≠e.addr) ∨ f≠4)
      (second_ : (∀x∈post.guards.right.head?,j≠post.loc x) ∨ f≠5) : read u.heap j f=read s.heap j f := by
    have different : j∉post.guards.right.head?.map post.loc ∨ f≠5 :=
      second_.imp_left (fun a m => by obtain ⟨x,mx,eq⟩ := Option.mem_map.mp m;exact a x mx eq.symm)
    exact (Edit.read_same _ _ _ _ different).trans (retired j f first_)
  have guard_ (q) (mq : q∈qs) (x) (mx : x∈post.guards.right.head?) : q.id≠post.loc x := by
    have visible : x∈I.visible := post.guards.publicCut ▸ List.mem_append_right _ (.tail _ (List.mem_of_head? mx))
    have data : HasPayload v.heap (ent.oldCell x) := by
      simpa [BridgeEntry.oldCell,visible] using (ent.publicRows x visible).choose_spec
    have ptr := (payload_fields data (frame.payloads x visible)).1
    obtain ⟨_,_,scalar,_⟩ := (scheduled.valid q mq).column
    intro eq
    change read s.heap q.id 0=some (.scalar _) at scalar
    change read s.heap (post.loc x) 0=some (.ptr _) at ptr
    rw [eq,ptr] at scalar
    cases scalar
  have tickets (q) (m : q∈qs) : TicketAt W J q u.heap := by
    apply (scheduled.valid q m).keep finalKeys
    intro j f hit
    rcases hit with ⟨rfl,_⟩|⟨i,⟨_,rfl⟩|⟨_,rfl|rfl⟩⟩
    · exact after _ _ (.inl (out q m)) (.inl (guard_ q m))
    all_goals exact after _ _ (.inr (by decide)) (.inr (by decide))
  have ordered : Scheduled W I J p u qs := ⟨tickets,(regs _ (by decide)).trans scheduled.head_,
    scheduled.links.copy (fun j m => by obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m;exact after _ 4 (.inl (out q mq)) (.inr (by decide))),
    scheduled.ids,scheduled.tags,scheduled.issued,scheduled.complete⟩
  have dirReads (f : Fin 9) : read u.heap dir f=read s.heap dir f :=
    after _ _ (.inl (fun i e m => Ne.symm (row_ne_dir phys.cache (archived i e (old_lost m).1)))) (.inl privateDir)
  have newRays : PhysicalRays W dir old now u := ⟨fun i => (dirReads _).trans (phys.table i),
    fun i => (dirReads _).trans (phys.cache i), fun i e me => by
      obtain ⟨val,at_,x,y,den⟩ := phys.stored i e me
      exact ⟨val,at_,(after _ _ (.inr (by decide)) (.inr (by decide))).trans x,
        (after _ _ (.inr (by decide)) (.inr (by decide))).trans y,(after _ _ (.inr (by decide)) (.inr (by decide))).trans den⟩,
    fun i => (regs _ (by rcases i with ⟨g,b⟩;cases g <;> cases b <;> decide)).trans (phys.regs i),(regs _ (by decide)).trans phys.port⟩
  have requests_ (i) : RequestData W I J p u.heap i old now := by
    refine ⟨kept i,fresh_ i,?_,privateRay i⟩
    intro e me mem
    obtain ⟨a,ma⟩ := Option.isSome_iff_exists.mp ((choose_old ok gp ex old earlier i.2 e).mpr mem)
    obtain rfl := kept i e me a ma
    have h := (choose_member ma).2
    have src := h.elim (fun m => rays (false,i.2) e m) (fun m => rays (true,i.2) e m)
    obtain ⟨a,b,adj,mix,span,one,two⟩ := src
    exact ⟨a,b,adj,mix,span,(after _ _ (.inr (by decide)) (.inr (by decide))).trans one,
      (after _ _ (.inr (by decide)) (.inr (by decide))).trans two⟩
  have run := Routine.seq_runs (5 : Reg) retire reset
  refine ⟨u,run.mono le_rfl (by rw [show t.size=s.size from congrArg Finset.card k];omega),
    ready,ordered,newRays,requests_,left,right,?_,finalKeys,after,regs⟩
  intro x mx
  refine ⟨finalKeys ▸ (publicRows x mx).1,?_⟩
  cases m : post.guards.right.head? with
  | none =>
    have before := retired (post.loc x) 5 (.inr (by decide))
    simpa [u,resetGuard,m,Edit.apply] using before.trans (publicRows x mx).2
  | some y =>
    by_cases eq : post.loc x=post.loc y
    · have visible : y∈I.visible := post.guards.publicCut ▸ List.mem_append_right _ (.tail _ (List.mem_of_head? m))
      have oldLive : post.loc y∈v.heap.keys := Retained.read_live ((ent.publicRows y visible).choose_spec.1)
      have newLive : post.loc y∈t.heap.keys := k ▸ (eq ▸ (publicRows x mx).1)
      rw [eq];exact (reset_hit _ m newLive).trans (reset_hit _ m oldLive).symm
    · have pre := after (post.loc x) 5 (.inr (by decide)) (.inl (fun q h => (Option.some.inj (m.symm.trans h)) ▸ eq))
      have miss : post.loc x∉post.guards.right.head?.map post.loc := by simp [m,Ne.symm eq]
      exact (pre.trans (publicRows x mx).2).trans (Edit.read_same _ _ _ _ (.inl miss)).symm

end DCH.Merger.Physical.PaperReplace
