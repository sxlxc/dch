module

public import DCH.Merger.Machine.ReplaceScheduledEntry
public import DCH.Merger.Machine.BridgeRegisteredQueue

/-! Register the four ray events and finish the initialization of
FindBridge on the heap left by finite scheduling. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

inductive BridgeEntry.SearchRow (ent : BridgeEntry post prior v room) : ℕ→Prop
  | source (g j) : j∈ent.gapContext.sourceIds g → ent.SearchRow j
  | bypass (g f j) : j∈groupIds (post.bank g) f → ent.SearchRow j
  | payload (q j f) : q∈I.visible → PayloadField (ent.oldCell q) j f → ent.SearchRow j
  | handle (q) : q∈I.visible ∨ (∃g,∃c∈post.chain g,c.point=q) → ent.SearchRow (post.loc q)
  | active (q) : q∈(J).points → ent.SearchRow (post.loc q)
  | slot (q g) : ent.SearchRow (room q g)

theorem BridgeEntry.SearchFrame.transfer {ent : BridgeEntry post prior v room} {s u : Mem}
    (frame : ent.SearchFrame s)
    (same : ∀j,ent.SearchRow j → ∀f : Fin 9,f≠5 → f≠6 → read u.heap j f=read s.heap j f)
    (live : ∀j∈s.heap.keys,j∈u.heap.keys)
    (regs : ∀k : Reg,k∈[1,3,5,16,17,19,24,25,26,27] → u.reg k=s.reg k) : ent.SearchFrame u := by
  refine ⟨fun g j mj f mf => (same _ (.source g j mj) f ?_ ?_).trans (frame.source g j mj f mf),
    fun g b j mj f mf => (same _ (.bypass g b j mj) f ?_ ?_).trans (frame.bypass g b j mj f mf),
    fun q mq j f mf => (same _ (.payload q j f mq mf) f ?_ ?_).trans (frame.payloads q mq j f mf),
    fun q mq => let old := frame.pair q mq
                ⟨(same _ (.handle q mq) _ (by decide) (by decide)).trans old.1,
                 (same _ (.slot q true) _ (by decide) (by decide)).trans old.2.1,
                 fun g => (same _ (.slot q g) _ (by decide) (by decide)).trans (old.2.2.1 g),
                 fun g m => live _ (old.2.2.2 g m)⟩,
    fun j mj => (regs j mj).trans (frame.ports j mj)⟩
  all_goals first | rcases mf with ⟨_,rfl⟩|⟨_,rfl|rfl⟩ <;> decide
                  | simp only [List.mem_cons,List.not_mem_nil,or_false] at mf;omega

theorem BridgeEntry.SearchFrame.registered {ent : BridgeEntry post prior v room} {s u : Mem} {dir}
    (frame : ent.SearchFrame s) (fr : RegistrationFrame s u dir)
    (rows : ∀j,ent.SearchRow j → j∈s.heap.keys ∧ j≠dir) : ent.SearchFrame u := by
  apply frame.transfer (fun j m f _ _ => fr.reads j (rows j m).1 f (.inl (rows j m).2)) (fun _ m => fr.live m)
  intro j mj
  apply fr.regs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mj
  rcases mj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def registerEntry : Routine (R+R) F := .seq (low 5) updateAddresses (enterScheduled.bank R)

/-- The old archive and the finite queue determine every ray request.
No list of retired rays or selected new ray identities is an input. -/
theorem BridgeEntry.register_entry (ent : BridgeEntry post prior v room)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) {extracted : Mem} {lost born} (delta : AddressedDelta I (J) extracted lost born (!d))
    (old : Ray→Option RayRow) (earlier : Correct I old) (s : Mem) (extra : Reg→Word) (dir : ℕ)
    (frame : ent.SearchFrame s) (reservedRows : ∀j,ent.SearchRow j → j∈s.heap.keys ∧ j≠dir)
    (port : s.reg 38=.ptr dir) (cache : RayScan.Directory s.heap dir post.chain) (table : Table s.heap dir old)
    (st : Stamped s.heap old) (head_ : s.reg 42=extracted.reg 42)
    (keptLinks : ∀j∈addresses lost,read s.heap j 4=read extracted.heap j 4)
    (oldColumns : ∀r∈lost,Column s.heap r)
    (eventAddr : Tagged→ℕ) (unique : Set.InjOn eventAddr I.eventSet)
    (finiteId : ∀u∈labelled ((J).side (!d)).toFinset lost,u.1=eventAddr u.2)
    (rayId : ∀i,∀e∈old i,e.addr=eventAddr (directed i.2 e))
    (rooms : ∀i,∀e∈old i,∀x g,room x g≠e.addr)
    (partners : ∀u∈labelled ((J).side (!d)).toFinset lost,NativePartners.Linked s.heap post.loc I.left.toFinset I.right.toFinset false u.1 u.2)
    (rays : ∀i,∀e∈old i,NativePartners.Linked s.heap post.loc I.left.toFinset I.right.toFinset i.2 e.addr (directed i.2 e))
    (qs : List Ticket) (queued : Scheduled (ent.scheduledContext old lost) I (J) p s qs)
    (bornRows : Stream s.heap born)
    (origin : ∀q∈qs,q.id∈addresses born ∨ ∃g,q.tagged∈remaining I (J) p g ∧ q.id=eventAddr q.tagged)
    (incoming : ∀x∈(J).points,read s.heap (post.loc x) 5=read v.heap (post.loc x) 5) :
    let W := ent.scheduledContext old lost
    ∃(u : Mem) (tmp : Reg→Word) (now : Ray→Option RayRow),
      registerEntry.Runs (s.extend extra) (u.extend tmp) (updateCost+50) (s.size+4) ∧ u.size≤s.size+4 ∧
      Correct (J) now ∧ Prepared W I (J) p u ∧ Scheduled W I (J) p u qs ∧ PhysicalRays W dir old now u ∧
      (∀i,RequestData W I (J) p u.heap i old now) ∧
      (∀i j,i≠j → ∀e∈now i,∀a∈now j,e.addr≠a.addr) ∧ (∀q∈qs,∀i,∀e∈now i,e.addr≠q.id) ∧
      (∀i,∀e∈now i,e.addr∉s.heap.keys ∨ ∃g,e∈old (g,i.2)) ∧
      W.lo.map Cell.point=post.guards.left.getLast? ∧ W.hi.map Cell.point=post.guards.right.head? ∧
      (∀x∈(J).points,post.loc x∈u.heap.keys ∧ read u.heap (post.loc x) 5=read (resetGuard v.heap post.loc post.guards.right) (post.loc x) 5) ∧
      (∀j∈s.heap.keys,∀f,(j≠dir ∨ ∀i,f≠addressField i) → ((∀i,∀e∈lostRay (J) old i,j≠e.addr) ∨ f≠4) →
        ((∀x∈post.guards.right.head?,j≠post.loc x) ∨ f≠5) → read u.heap j f=read s.heap j f) ∧
      (∀j∈s.heap.keys,j∈u.heap.keys) ∧ AllocationCover s.heap u.heap now ∧
      ∀k : Reg,k∉[6,7,8,9,42,46,70,71] → u.reg k=s.reg k := by
  let W := ent.scheduledContext old lost
  have oldEvent (i) (e) (m : e∈old i) : directed i.2 e∈I.eventSet :=
    (issued_iff ok gp ex i.2 e).mpr ⟨i.1,(earlier i).symm.trans (by rw [show old i=some e from m];rfl)⟩
  have apart (i j) (ne : i≠j) (e) (me : e∈old i) (a) (ma : a∈old j) : e.addr≠a.addr := by
    intro hit
    have equal := unique (oldEvent i e me) (oldEvent j a ma) ((rayId i e me).symm.trans (hit.trans (rayId j a ma)))
    exact ne (ray_tag_unique earlier (z:=directed j.2 a) (by rw [show old i=some e from me];simp [equal]) (by rw [show old j=some a from ma];rfl))
  have foreign_ : Foreign dir W.xs W.roots := by
    intro g
    refine ⟨(reservedRows _ (.source g _ List.mem_cons_self)).2,?_⟩
    intro c m
    exact ⟨(reservedRows _ (.source g _ (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (f:=Cell.addr) m))))).2,
      (reservedRows _ (.source g _ (.tail _ (List.mem_append_right _ (List.mem_map_of_mem (f:=Cell.base) m))))).2⟩
  have free := scheduled_ne_old_ray ok gp ex earlier st bornRows unique rayId origin
  have nul := ((frame.ports 5 (by decide)).trans (ent.ports _ (by decide))).trans post.ports.2.2.2.2.2.2.2.2.2.1
  have zero := ((frame.ports 19 (by decide)).trans (ent.ports _ (by decide))).trans post.ports.2.2.2.2.2.2.2.2.1
  obtain ⟨z,tmp,now,reg,sz,installed,queue⟩ := register_scheduled gp' ex' extra (frame.scene (fun _ => [])) queued foreign_ port cache table st apart free rooms
    (fun x g => (reservedRows _ (.slot x g)).1) nul zero
  have fr := installed.frame
  have rayField (i) (e) (me : e∈old i) (f) := fr.reads e.addr (Retained.read_live (st i e me).choose_spec.2.1) f (.inl (row_ne_dir cache (st i e me)))
  have colField (r) (mr : r∈lost) (f) :=
    fr.reads r.1 (Retained.read_live (oldColumns r mr).choose_spec.2.1) f (.inl (Column.ne_directory (oldColumns r mr) cache))
  have fresh_ (i) (e) (me : e∈now i) (absent : choose e.point (old (false,i.2)) (old (true,i.2))=none) (g) (a) (ma : a∈old (g,i.2)) :
      e.addr≠a.addr := fun eq => installed.fresh_ i e me absent (eq ▸ Retained.read_live (st (g,i.2) a ma).choose_spec.2.1)
  have stamp : Stamped z.heap old := by
    intro i e me
    obtain ⟨w,valid,x,y,den⟩ := st i e me
    exact ⟨w,valid,(rayField i e me _).trans x,(rayField i e me _).trans y,(rayField i e me _).trans den⟩
  have linked {j tag b} (v : NativePartners.Linked s.heap post.loc I.left.toFinset I.right.toFinset b j tag)
      (same : ∀f,read z.heap j f=read s.heap j f) : NativePartners.Linked z.heap post.loc I.left.toFinset I.right.toFinset b j tag := by
    obtain ⟨x,y,edge,mix,span,lft,rgt⟩ := v
    exact ⟨x,y,edge,mix,span,(same 2).trans lft,(same 3).trans rgt⟩
  have finiteLinks (j) (m : j∈addresses lost) : read z.heap j 4=read extracted.heap j 4 := by
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
    exact (colField r mr 4).trans (keptLinks _ m)
  have addresses_ (x) (mx : x∈labelled ((J).side (!d)).toFinset lost) : ∀f,read z.heap x.1 f=read s.heap x.1 f := by
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mx
    exact colField r mr
  have guard_ (x) (mx : x∈post.guards.right.head?) : dir≠post.loc x :=
    Ne.symm (reservedRows _ (.handle x (.inl (post.guards.publicCut ▸ List.mem_append_right _ (.tail _ (List.mem_of_head? mx)))))).2
  obtain ⟨u,enter,prepared,scheduled,physical,requests_,lo,hi,inc,keys,fields,regs⟩ := ent.enter_scheduled ok legal gp gp' ex ex' delta old now earlier installed.current z (frame.registered fr reservedRows) dir
    ((fr.regs _ (by decide)).trans head_) finiteLinks eventAddr unique finiteId rayId installed.reuse fresh_
    (fun x mx => linked (partners x mx) (addresses_ x mx)) (fun i e me => linked (rays i e me) (rayField i e me)) stamp installed.physical qs queue
    (fun q mq i e me => free q mq i e (old_lost me).1) guard_ installed.rooms (fun x mx =>
      let pair := reservedRows _ (.active x mx)
      ⟨fr.live pair.1,(fr.reads _ pair.1 5 (.inl pair.2)).trans (incoming x mx)⟩)
  have result := Routine.seq_runs (low 5) reg (enterScheduled.bank_runs tmp enter)
  have size : u.size=z.size := congrArg Finset.card keys
  refine ⟨u,tmp,now,result.mono (by omega) (by omega),by omega,installed.current,prepared,scheduled,physical,requests_,installed.distinct,installed.tickets,installed.origin,
    lo,hi,inc,fun j mj f a b c => (fields j f b c).trans (fr.reads j mj f a),fun j mj => keys ▸ fr.live mj,
    fun _ m => installed.cover _ (keys ▸ m),?_⟩
  intro j mj
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at mj
  exact (regs _ (by simp [mj])).trans (fr.regs _ (by simp [mj]))

end DCH.Merger.Physical.PaperReplace
