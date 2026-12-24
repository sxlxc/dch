module

public import DCH.Merger.Machine.BridgeFiniteEndpointIndex
public import DCH.Merger.Machine.BridgeBucketBatch

/-! The finite-tag room index on the permanent vertex records. Publishing
the rows of a delta initializes or extends it; retiring a delta removes
precisely its tags. Both statements concern the heap returned by the walk. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.EndpointIndex
open PointerMachine FingerTree.Code SourceSplice Capture RayScan Overlay
open scoped Classical

def Live (h : Storage) (e : Entry) := e.outgoing∈h.keys ∧ e.incoming∈h.keys

theorem Stored.live {h : Storage} {e : Entry} (s : Stored h e) : Live h e := ⟨s.liveLeft,s.liveRight⟩

theorem Live.after {h : Storage} {e : Entry} (s : Live h e) (ins : Bool) (other : Entry) : Live (paint ins h other) e := by
  simpa only [Live,paint_keys] using s

theorem live_read (ins : Bool) {h : Storage} {e : Entry} (s : Live h e) (j : ℕ) (f : Fin 9) :
    read (paint ins h e) j f =
      if (j=e.outgoing ∧ f=incidentField true) ∨ (j=e.incoming ∧ f=incidentField false) then some (value ins e) else read h j f := by
  have rhs : e.incoming∈(setField h e.outgoing (incidentField true) (value ins e)).keys := by rw [set_keys];exact s.2
  rw [paint,set_read rhs,set_read s.1]
  split_ifs <;> tauto

def hit (e : Entry) (i : ℕ) (f : Fin 9) :=
  (i=e.outgoing ∧ f=incidentField true) ∨ (i=e.incoming ∧ f=incidentField false)

theorem fold_miss (ins : Bool) (xs : List Entry) (h : Storage) (i : ℕ) (f : Fin 9)
    (st : ∀e∈xs,Live h e) (miss : ∀e∈xs,¬hit e i f) :
    read (xs.foldl (paint ins) h) i f=read h i f := by
  induction xs generalizing h with
  | nil => rfl
  | cons e es ih =>
    have front := st e List.mem_cons_self
    have rest := ih (paint ins h e) (fun q m => (st q (.tail _ m)).after ins e) (fun q m => miss q (.tail _ m))
    exact rest.trans (by
      rw [live_read ins front]
      have no := miss e List.mem_cons_self
      unfold hit at no
      simp only [no, ite_false])

theorem fold_hit (ins : Bool) (xs : List Entry) (h : Storage) (i : ℕ) (f : Fin 9) (w : Word)
    (st : ∀e∈xs,Live h e) (some_ : ∃e∈xs,hit e i f)
    (agree : ∀e∈xs,hit e i f → value ins e=w) :
    read (xs.foldl (paint ins) h) i f=some w := by
  induction xs generalizing h with
  | nil => simp at some_
  | cons e es ih =>
    have front := st e List.mem_cons_self
    have st' (q) (m : q∈es) := (st q (.tail _ m)).after ins e
    by_cases later : ∃q∈es,hit q i f
    · exact ih (paint ins h e) st' later (fun q m => agree q (.tail _ m))
    · have first : hit e i f := by
        obtain ⟨q,m,x⟩ := some_
        obtain rfl := (List.mem_cons.mp m).resolve_right (fun m => later ⟨q,m,x⟩)
        exact x
      exact (fold_miss ins es _ _ _ st' (fun q m hq => later ⟨q,m,hq⟩)).trans
        (by
          rw [live_read ins front]
          have val := agree e List.mem_cons_self first
          unfold hit at first
          simp only [first,ite_true,val])

def Entries (I : Inputs) (loc : Point→ℕ) (room : Point→Bool→ℕ) (addr : Tagged→ℕ) (zs : List Tagged) :=
  zs.map (fun z => entry loc room (addr z) (RequestQueue.partner I z))

def Image (h : Storage) (I : Inputs) (room : Point→Bool→ℕ) (addr : Tagged→ℕ) (tags : Finset Tagged) :=
  ∀q∈I.points,∀g : Bool,
    (∀z∈finiteIncident I q g,z∈tags → read h (room q false) (incidentField g)=some (.ptr (addr z))) ∧
    (Disjoint (finiteIncident I q g) tags → read h (room q false) (incidentField g)=some .nil)

theorem Image.blank {h I room addr} (clear : ∀q∈I.points,∀g,read h (room q false) (incidentField g)=some .nil) :
    Image h I room addr ∅ := fun q m g => ⟨fun _ _ z => (Finset.notMem_empty _ z).elim,fun _ => clear q m g⟩

theorem Image.pivot {h I room addr} (old : Image h I room addr I.eventSet) (ok : I.Legal)
    (gp : GeneralPosition I.points) (ex : exclusive I) {p : Point} (mp : p∈I.points) :
    ∃rows : Bool→Option Tagged,(∀g z,z∈rows g ↔ z∈finiteIncident I p g) ∧
      ∀g,read h (room p false) (incidentField g)=some (name ((rows g).map addr)) := by
  have one (g) : ∃r : Option Tagged,(∀z,z∈r ↔ z∈finiteIncident I p g) ∧
      read h (room p false) (incidentField g)=some (name (r.map addr)) := by
    by_cases m : ∃z,z∈finiteIncident I p g
    · obtain ⟨z,mz⟩ := m
      refine ⟨some z,fun k => ⟨fun eq => (Option.mem_some_iff.mp eq) ▸ mz,
        fun mk => Option.mem_some_iff.mpr ((Finset.card_le_one.mp (finiteIncident_card ok gp ex p g)) _ mz _ mk)⟩,
        (old p mp g).1 z mz (Finset.mem_filter.mp mz).1⟩
    · refine ⟨none,?_,(old p mp g).2 (Finset.disjoint_left.mpr (fun z mz _ => m ⟨z,mz⟩))⟩
      intro z
      simp [show z ∉ finiteIncident I p g from fun hz => m ⟨z,hz⟩]
  choose r shape field using one
  exact ⟨r,shape,field⟩

theorem incident_iff {I : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    {z : Tagged} {q : Point} {g : Bool} (seen : z∈I.eventSet) (tag : z.tag=.finite) :
    z∈finiteIncident I q g ↔ (if g then (RequestQueue.partner I z).1 else (RequestQueue.partner I z).2)=q := by
  have v := RequestQueue.partner_spec ok gp ex seen
  constructor
  · intro m
    obtain ⟨_,_,other,yes,h⟩ := Finset.mem_filter.mp m
    have eq : other=RequestQueue.partner I z := event_edge_unique upperVertex_x_injective yes.1 v.1 z.tag yes.2.1 v.2.1
    exact eq ▸ h
  · exact fun eq => Finset.mem_filter.mpr ⟨seen,tag,_,v,eq⟩

private theorem hits_iff {I : Inputs} {loc : Point→ℕ} {room : Point→Bool→ℕ} {addr : Tagged→ℕ} (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (inj : Set.InjOn (fun q => room q false) I.points) {z q g} (seen : z∈I.eventSet)
    (tag : z.tag=.finite) (mq : q∈I.points) :
    hit (entry loc room (addr z) (RequestQueue.partner I z)) (room q false) (incidentField g) ↔ z∈finiteIncident I q g := by
  let e := RequestQueue.partner I z
  have v := RequestQueue.partner_spec ok gp ex seen
  rw [incident_iff ok gp ex seen tag]
  have left : room q false=room e.1 false ↔ e.1=q := ⟨fun eq => (inj mq (upperVertices_subset _ v.1.1) eq).symm,fun eq => eq ▸ rfl⟩
  have right : room q false=room e.2 false ↔ e.2=q := ⟨fun eq => (inj mq (upperVertices_subset _ v.1.2.1) eq).symm,fun eq => eq ▸ rfl⟩
  cases g
  · simpa [hit,entry,incidentField,e] using right
  · simpa [hit,entry,incidentField,e] using left

variable {I : Inputs} {loc : Point→ℕ} {room : Point→Bool→ℕ} {addr : Tagged→ℕ} {h : Storage}
  {zs : List Tagged} {tags : Finset Tagged}
local notation "rows" => Entries I loc room addr zs

private theorem hits {i g} (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (inj : Set.InjOn (fun q => room q false) I.points) (owned : i∈I.points)
    (finite : ∀z∈zs,z∈I.eventSet ∧ z.tag=.finite) :
    ∀e∈rows,hit e (room i false) (incidentField g) ↔ ∃z∈zs,z∈finiteIncident I i g ∧
      e=entry loc room (addr z) (RequestQueue.partner I z) := by
  intro e m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  refine ⟨fun hit_ => ⟨z,mz,(hits_iff ok gp ex inj (finite z mz).1 (finite z mz).2 owned).mp hit_,rfl⟩,?_⟩
  rintro ⟨k,mk,inc,eq⟩
  rw [eq]
  exact (hits_iff ok gp ex inj (finite k mk).1 (finite k mk).2 owned).mpr inc

theorem enroll_image (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (inj : Set.InjOn (fun q => room q false) I.points) (v : Image h I room addr tags)
    (finite : ∀z∈zs,z∈I.eventSet ∧ z.tag=.finite) (st : ∀e∈rows,Live h e) :
    Image ((rows).foldl (paint true) h) I room addr (tags∪zs.toFinset) := by
  intro q mq g
  have describe := hits (loc:=loc) (addr:=addr) (g:=g) ok gp ex inj mq finite
  let found := ∃e∈rows,hit e (room q false) (incidentField g)
  have occurs (z) (m : z∈zs) (hz : z∈finiteIncident I q g) : found :=
    ⟨_,List.mem_map_of_mem (f:=fun x => entry loc room (addr x) (RequestQueue.partner I x)) m,
      (hits_iff ok gp ex inj (finite z m).1 (finite z m).2 mq).mpr hz⟩
  by_cases any : found
  · have names (z) (hz : z∈finiteIncident I q g) : ∀e∈rows,hit e (room q false) (incidentField g) → value true e=.ptr (addr z) := by
      intro e m hit_
      obtain ⟨k,_,hk,rfl⟩ := (describe e m).mp hit_
      rw [show k=z from (Finset.card_le_one.mp (finiteIncident_card ok gp ex q g)) _ hk _ hz]
      rfl
    refine ⟨fun z hz _ => fold_hit true _ _ _ _ _ st any (names z hz),?_⟩
    intro apart
    obtain ⟨e,me,hit_⟩ := any
    obtain ⟨z,mz,hz,_⟩ := (describe e me).mp hit_
    exact (Finset.disjoint_left.mp apart hz (Finset.mem_union_right _ (List.mem_toFinset.mpr mz))).elim
  · have same := fold_miss true _ _ _ _ st (fun e m hit_ => any ⟨e,m,hit_⟩)
    refine ⟨fun z hz mz => same.trans ((v q mq g).1 z hz ((Finset.mem_union.mp mz).resolve_right
        (fun m => any (occurs z (List.mem_toFinset.mp m) hz)))),
      fun apart => same.trans ((v q mq g).2 (apart.mono_right Finset.subset_union_left))⟩

theorem retire_image (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (inj : Set.InjOn (fun q => room q false) I.points) (v : Image h I room addr tags)
    (finite : ∀z∈zs,z∈I.eventSet ∧ z.tag=.finite) (st : ∀e∈rows,Live h e) :
    Image ((rows).foldl (paint false) h) I room addr (tags \ zs.toFinset) := by
  intro q mq g
  have describe := hits (loc:=loc) (addr:=addr) (g:=g) ok gp ex inj mq finite
  by_cases any : ∃e∈rows,hit e (room q false) (incidentField g)
  · have clear := fold_hit false _ _ _ _ .nil st any (fun _ _ _ => rfl)
    obtain ⟨e,m,hey⟩ := any
    obtain ⟨z,mz,hz,_⟩ := (describe e m).mp hey
    refine ⟨fun y hy tags_ => ?_,fun _ => clear⟩
    have eq : y=z := (Finset.card_le_one.mp (finiteIncident_card ok gp ex q g)) _ hy _ hz
    exact ((Finset.mem_sdiff.mp tags_).2 (eq ▸ List.mem_toFinset.mpr mz)).elim
  · have same := fold_miss false _ _ _ _ st (fun e m mh => any ⟨e,m,mh⟩)
    refine ⟨fun z hz mz => same.trans ((v q mq g).1 z hz (Finset.mem_sdiff.mp mz).1),?_⟩
    intro empty
    apply same.trans ((v q mq g).2 _)
    apply Finset.disjoint_left.mpr
    intro z iz mz
    apply Finset.disjoint_left.mp empty iz
    refine Finset.mem_sdiff.mpr ⟨mz,fun listed => any ⟨_,List.mem_map_of_mem (f:=fun x => entry loc room (addr x) (RequestQueue.partner I x))
      (List.mem_toFinset.mp listed),(hits_iff ok gp ex inj (finite z (List.mem_toFinset.mp listed)).1
        (finite z (List.mem_toFinset.mp listed)).2 mq).mpr iz⟩⟩

theorem Image.same_finite {other : Finset Tagged} (v : Image h I room addr tags)
    (agree : ∀z : Tagged,z.tag=.finite → (z∈tags ↔ z∈other)) : Image h I room addr other := by
  intro q mq g
  refine ⟨fun z inc mz => (v q mq g).1 z inc ((agree z (Finset.mem_filter.mp inc).2.1).mpr mz),?_⟩
  intro dis
  apply (v q mq g).2 (Finset.disjoint_left.mpr _)
  exact fun z inc mz => Finset.disjoint_left.mp dis inc ((agree z (Finset.mem_filter.mp inc).2.1).mp mz)

/-- The two index fields survive changes to all other parts of the archive. -/
theorem Image.frame {k : Storage} (v : Image h I room addr tags)
    (keep : ∀q∈I.points,∀g,read k (room q false) (incidentField g)=read h (room q false) (incidentField g)) :
    Image k I room addr tags := by
  intro q mq g
  rw [keep q mq g]
  exact v q mq g

theorem Image.after_splice {d p L} (ok : I.Legal) (edit : LegalReplace I d p L)
    (oldGP : GeneralPosition I.points) (gp : GeneralPosition (I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L)) {k : Storage} {r' : Point→Bool→ℕ} {a' : Tagged→ℕ}
    (v : Image h I room addr (I.eventSet \ EventIndex.removeTags I (I.replace d p L) p))
    (stable : ∀z∈I.eventSet \ EventIndex.removeTags I (I.replace d p L) p,a' z=addr z)
    (copied : ∀q∈(I.replace d p L).points,q∈I.points → ∀g,
      read k (r' q false) (incidentField g)=read h (room q false) (incidentField g))
    (fresh : ∀q∈(I.replace d p L).points,q∉I.points → ∀g,read k (r' q false) (incidentField g)=some .nil) :
    let J := I.replace d p L
    Image k J r' a' (J.eventSet \ requests I J p) := by
  let J := I.replace d p L
  have kept := EventIndex.untouched_sets I J p
  have partner := (EventIndex.replacement_delta ok edit oldGP gp ex ex').2.2
  change Image k J r' a' (J.eventSet \ requests I J p)
  intro q mq g
  have iff_ (z : Tagged) (old : z∈I.eventSet \ EventIndex.removeTags I J p) (tag : z.tag=.finite) :
      z∈finiteIncident I q g ↔ z∈finiteIncident J q g := by
    rw [incident_iff ok oldGP ex (Finset.mem_sdiff.mp old).1 tag,
        incident_iff edit.result gp ex' (Finset.mem_sdiff.mp (kept ▸ old)).1 tag,partner z old]
  refine ⟨?_,?_⟩
  · intro z inc now
    have was := kept.symm ▸ now
    have old := (iff_ z was (Finset.mem_filter.mp inc).2.1).mpr inc
    obtain ⟨_,_,e,edge,eq⟩ := Finset.mem_filter.mp old
    have orig : q∈I.points := by
      cases g
      · exact eq ▸ upperVertices_subset _ edge.1.2.1
      · exact eq ▸ upperVertices_subset _ edge.1.1
    rw [copied q mq orig g,stable z was]
    exact (v q orig g).1 z old was
  · intro empty
    by_cases orig : q∈I.points
    · rw [copied q mq orig g]
      apply (v q orig g).2 (Finset.disjoint_left.mpr _)
      intro z old was
      exact Finset.disjoint_left.mp empty ((iff_ z was (Finset.mem_filter.mp old).2.1).mp old) (kept ▸ was)
    · exact fresh q mq orig g

/-- Creation publishes the pointers directly from the finite event queue.
    The execution reads both endpoint handles and follows their room links. -/
theorem create (s : Mem) (f : Fin 9) (nl : f≠incidentField true) (nr : f≠incidentField false)
    (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (inj : Set.InjOn (fun q => room q false) I.points)
    (clear : ∀q∈I.points,∀g,read s.heap (room q false) (incidentField g)=some .nil)
    (listed : ∀z,z∈zs ↔ z∈I.eventSet ∧ z.tag=.finite)
    (partners : ∀z∈zs,NativePartners.Linked s.heap loc I.left.toFinset I.right.toFinset false (addr z) z)
    (rooms : ∀q∈upperVertices I.points,Room s.heap loc room q)
    (links : Links s.heap f (zs.map addr) .nil)
    (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) (ptr : s.reg 36=nextAt (zs.map addr) .nil) :
    ∃t,(program true f).Runs s t (FiniteQueue.mark.cost+1+(((advance true f).cost+2)*zs.length+1)) s.size ∧
      Image t.heap I room addr I.eventSet ∧ t.heap=(rows).foldl (paint true) s.heap ∧
      ∀k : Reg,k∉[36,37,68,69] → t.reg k=s.reg k := by
  have st (e) (m : e∈rows) : Stored s.heap e := by
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact stored_of_linked ok gp ex ((listed z).mp mz).1 (partners z mz) rooms
  have ids : (rows).map Entry.event=zs.map addr := by simp [Entries,entry,Function.comp_def]
  obtain ⟨t,go,heap,registers⟩ := run true f nl nr s (rows) st (ids ▸ links) nul zero (ids ▸ ptr)
  refine ⟨t,by simpa [Entries] using go,heap ▸ ?_,heap,registers⟩
  apply (enroll_image ok gp ex inj (Image.blank clear) (fun z mz => (listed z).mp mz) (fun e m => (st e m).live)).same_finite
  intro z tag
  simp [listed,tag]

end DCH.Merger.Physical.BridgeCode.RepairBatch.EndpointIndex
