module

public import DCH.Merger.Machine.BridgeFinitePhase
public import DCH.Merger.Machine.BridgeRetirementDirectory

/-! The four ray registrations run after the finite schedule. Their new
public rows are disjoint from all finite tickets, including a crossing
at the same abscissa as a ray. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch
open PointerMachine FingerTree.Code SourceSplice Overlay Capture CertificateDifference RayScan
open FiniteQueue (Ticket)
open scoped Classical

private theorem live_of_field {h : Storage} {j f w} (field : read h j f=some w) : j∈h.keys :=
  Finmap.mem_of_lookup_eq_some (fetch field).choose_spec.1

theorem Column.ne_directory {h : Storage} {r dir xs} (col : Column h r) (cache : RayScan.Directory h dir xs) : r.1≠dir := by
  intro eq
  obtain ⟨_,_,_,den⟩ := col
  have atEnd := cache (true,true)
  change read h dir 7=some (word (atRay xs true true).head?) at atEnd
  rw [eq,atEnd] at den
  cases m : (atRay xs true true).head? <;> simp [m,word] at den

private theorem stream_ne_ray {h : Storage} {e : RayRow} (row : e.Stored h) {ys : List Row} (st : Stream h ys) :
    ∀j∈addresses ys,j≠e.addr := by
  obtain ⟨_,_,_,y,_⟩ := row
  induction ys with
  | nil => simp [addresses]
  | cons r rs ih =>
    intro j mj
    rcases List.mem_cons.mp mj with rfl|m
    · intro eq
      have link := st.2.1
      rw [eq,y] at link
      cases rs <;> cases link
    · exact ih st.2.2 _ m

/-- Old rays and finite survivors are distinguished by the original
injective event map. New finite tickets are distinguished by the actual
type of their stream link. -/
theorem scheduled_ne_old_ray {I J : Inputs} {p : Point} {qs : List Ticket} {born : List Row} {old : Ray→Option RayRow} {addr : Tagged→ℕ} {h : Storage}
    (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (correct : Correct I old) (stored : Stamped h old) (st : Stream h born)
    (unique : Set.InjOn addr I.eventSet) (rayId : ∀i,∀e∈old i,e.addr=addr (directed i.2 e))
    (origin : ∀q∈qs,Ticket.id q∈addresses born ∨ ∃g,q.tagged∈remaining I J p g ∧ q.id=addr q.tagged) :
    ∀q∈qs,∀i,∀e∈old i,q.id≠e.addr := by
  intro q mq i e me
  rcases origin q mq with m|⟨g,m,eq⟩
  · exact stream_ne_ray (stored i e me) st _ m
  · obtain ⟨active,finite,_⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp m).1
    have earlier : directed i.2 e∈I.eventSet := by
      apply (issued_iff ok gp ex i.2 e).mpr
      refine ⟨i.1,(correct i).symm.trans ?_⟩
      rw [show old i=some e from me];rfl
    intro hit
    have same := congrArg Tagged.tag (unique active earlier (eq.symm.trans (hit.trans (rayId i e me))))
    rw [finite] at same
    cases b : i.2 <;> simp [directed,b] at same

/-- Changes made by registration to the preexisting heap. The directory
is the only previously allocated row whose fields can change. -/
structure RegistrationFrame (s u : Mem) (dir : ℕ) : Prop where
  reads : ∀j∈s.heap.keys,∀f,(j≠dir ∨ ∀i,f≠addressField i) → read u.heap j f=read s.heap j f
  regs : ∀k : Reg,k∉[6,7,8,9] → u.reg k=s.reg k

theorem RegistrationFrame.live {s u dir} (fr : RegistrationFrame s u dir) {j} (m : j∈s.heap.keys) : j∈u.heap.keys := by
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
  have rd : read s.heap j 8=some (r 8) := by simp [FingerTree.Code.read,lk]
  exact live_of_field ((fr.reads j m 8 (.inr (by rintro ⟨a,b⟩;cases a <;> cases b <;> decide))).trans rd)

theorem Scheduled.across_directory {s u : Mem} {dir W J qs I p oldSources}
    (sc : Scheduled W I J p s qs) (get : ∀j∈s.heap.keys,j≠dir → ∀f,read u.heap j f=read s.heap j f)
    (live : ∀j∈s.heap.keys,j∈u.heap.keys) (head_ : u.reg 36=s.reg 36)
    (cache : RayScan.Directory s.heap dir oldSources) (foreign_ : Foreign dir W.xs W.roots) :
    Scheduled W I J p u qs := by
  refine ⟨?_,head_.trans sc.head_,sc.links.copy ?_,sc.ids,sc.tags,sc.issued,sc.complete⟩
  · intro q mq
    let v := sc.valid q mq
    have off : q.id≠dir := Column.ne_directory v.column cache
    have own (f) := get q.id v.owned off f
    have member (i : Fin 6) : ∃g,q.proposal.cells i∈W.xs g := by
      fin_cases i <;> first
      | exact ⟨false,v.source.left.members.1⟩
      | exact ⟨false,v.source.left.members.2⟩
      | exact ⟨true,v.source.right.members.1⟩
      | exact ⟨true,v.source.right.members.2⟩
    have pay (i : Fin 6) : HasPayload u.heap (q.proposal.cells i) := by
      obtain ⟨g,m⟩ := member i
      let c := q.proposal.cells i
      have before := v.stored.data i
      have pair := (foreign_ g).2 c m
      have shell := live_of_field before.1
      obtain ⟨_,lk,_,_⟩ := before.2
      have base := Finmap.mem_of_lookup_eq_some lk
      apply payload_fields before
      rintro j f (⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩)
      · exact get _ shell pair.1 _
      all_goals exact get _ base pair.2 _
    obtain ⟨a,b,x,y⟩ := v.column
    exact ⟨⟨(own _).trans v.stored.a,(own _).trans v.stored.b,(own _).trans v.stored.c,(own _).trans v.stored.d,pay⟩,
      ⟨a,b,(own _).trans x,(own _).trans y⟩,v.meet,v.source,live _ v.owned,v.private_⟩
  · intro j mj
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mj
    exact get _ (sc.valid q mq).owned (Column.ne_directory (sc.valid q mq).column cache) 4

/-- Evidence about the identities actually returned by the four code
paths that reuse or allocate an event. -/
structure Registered (W : Context) (J : Inputs) (dir : ℕ) (old now : Ray→Option RayRow)
    (s u : Mem) (qs : List Ticket) : Prop where
  current : Correct J now
  physical : PhysicalRays W dir old now u
  reuse : ∀i,∀e∈now i,∀a∈choose e.point (old (false,i.2)) (old (true,i.2)),e=a
  fresh_ : ∀i,∀e∈now i,choose e.point (old (false,i.2)) (old (true,i.2))=none → e.addr∉s.heap.keys
  distinct : ∀i j,i≠j → ∀e∈now i,∀a∈now j,e.addr≠a.addr
  tickets : ∀q∈qs,∀i,∀e∈now i,e.addr≠q.id
  rooms : ∀i,∀e∈now i,∀x g,W.room x g≠e.addr
  frame : RegistrationFrame s u dir
  cover : AllocationCover s.heap u.heap now

theorem Registered.origin {W J dir old now s u qs} (result : Registered W J dir old now s u qs)
    (i) (e) (me : e∈now i) : e.addr∉s.heap.keys ∨ ∃g,e∈old (g,i.2) := by
  cases c : choose e.point (old (false,i.2)) (old (true,i.2)) with
  | none => exact .inl (result.fresh_ i e me c)
  | some a =>
    obtain rfl := result.reuse i e me a c
    exact .inr ((choose_member c).2.elim (fun m => ⟨false,m⟩) (fun m => ⟨true,m⟩))

theorem register_scheduled {W : Context} {I J p s qs dir old}
    (gp : GeneralPosition J.points) (dis : exclusive J) (extra : Reg→Word) (scene : CrossingRoute.Scene J s W.xs W.roots W.bank W.loc W.room)
    (queue : Scheduled W I J p s qs) (foreign_ : Foreign dir W.xs W.roots) (port : s.reg 38=.ptr dir)
    (cache : RayScan.Directory s.heap dir W.xs) (table : Table s.heap dir old) (stored : Stamped s.heap old)
    (apart : ∀i j,i≠j → ∀e∈old i,∀a∈old j,e.addr≠a.addr)
    (tickets : ∀q∈qs,∀i,∀e∈old i,q.id≠e.addr)
    (rooms : ∀i,∀e∈old i,∀x g,W.room x g≠e.addr) (resident : ∀x g,W.room x g∈s.heap.keys)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃u tmp now,updateAddresses.Runs (s.extend extra) (u.extend tmp) updateCost (s.size+4) ∧ u.size≤s.size+4 ∧
      Registered W J dir old now s u qs ∧ Scheduled W I J p u qs := by
  obtain ⟨u,tmp,now,run,size,correct,tab,st,fingers,backup_,reuse,new_,allocated,cover,reads,regs⟩ :=
    update_addresses s extra J gp dis W.xs W.roots scene.sources scene.points scene.headers dir foreign_ port cache old table stored nil_ zero
  let fr : RegistrationFrame s u dir := ⟨reads,regs⟩
  have oldLive (i) (e) (me : e∈old i) := live_of_field (stored i e me).choose_spec.2.1
  have separate (i) (e) (me : e∈now i) (absent : choose e.point (old (false,i.2)) (old (true,i.2))=none)
      (j) (a) (ma : a∈old j) : e.addr≠a.addr := fun eq => new_ i e me absent (eq ▸ oldLive j a ma)
  have away (k : ℕ) (live : k∈s.heap.keys) (different : ∀i,∀e∈old i,k≠e.addr) (i) (e) (me : e∈now i) : k≠e.addr := by
    cases sel : choose e.point (old (false,i.2)) (old (true,i.2)) with
    | none => exact fun eq => new_ i e me sel (eq ▸ live)
    | some a =>
      obtain rfl := reuse i e me a sel
      exact (choose_member sel).2.elim (different (false,i.2) e) (different (true,i.2) e)
  exact ⟨u,tmp,now,run,size,⟨correct,⟨tab,fingers,st,backup_,(regs _ (by decide)).trans port⟩,reuse,new_,
    registered_apart old now correct apart reuse separate allocated,
    fun q mq i e me => (away _ (queue.valid q mq).owned (tickets q mq) i e me).symm,
    fun i e me x g => away _ (resident x g) (fun j a ma => rooms j a ma x g) i e me,fr,cover⟩,
    queue.across_directory (fun j m ne f => reads j m f (.inl ne)) (fun _ m => fr.live m) (regs _ (by decide)) cache foreign_⟩

end DCH.Merger.Physical.BridgeCode.RepairBatch
