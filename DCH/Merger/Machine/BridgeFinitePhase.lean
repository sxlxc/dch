module

public import DCH.Merger.Machine.BridgeFiniteIndexRenewal

/-! The finite part of Replace, immediately before updating the four ray
addresses. The returned finite queue is ready for bridge dispatch and
the old index has forgotten exactly the retiring and incident finite tags. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
open PointerMachine FingerTree.Code SourceSplice Capture RayScan Overlay CertificateDifference CertificateEventDelta
open EndpointIndex (Image Contacts)
open FiniteQueue (Ticket)
open scoped Classical

def finitePhase (d : Bool) : Routine R F := .seq 5 (finiteRepair d) EndpointIndex.purge
def phaseCost (d : Bool) (n : ℕ) := finiteCost d n+1+EndpointIndex.purgeCost 12

theorem phaseCost_linear (d : Bool) (n : ℕ) : phaseCost d n≤
    (max (finiteCost false 0) (finiteCost true 0)+(step false).cost+(step true).cost+4+1+EndpointIndex.purgeCost 12)*(1+n) := by
  have bound := finiteCost_linear d n
  have pay := Nat.mul_le_mul_left (EndpointIndex.purgeCost 12) (show 1≤1+n by omega)
  simp only [Nat.mul_one] at pay
  unfold phaseCost
  simp only [Nat.add_mul,Nat.one_mul] at *
  omega

structure FiniteInput (W : Context) (I : Inputs) (d : Bool) (p : Point) (L : List Point) (addr : Tagged→ℕ)
    (t : Mem) (lost born : List Row) : Prop where
  unique : Set.InjOn addr I.eventSet
  located : ∀r∈lost,r.1=addr (atColumn ((I.replace d p L).side (!d)).toFinset r.2)
  points : ∀i,(W.xs i).map Cell.point=UpperChain ((I.replace d p L).side i).toFinset
  supports : ∀r∈born,BirthSupport W t.heap r
  stream : Stream t.heap born
  nil_ : t.reg 5=.nil
  zero : t.reg 19=.scalar 0
  sources : ∀i,Thread t.heap (W.roots i) (W.xs i)
  header : t.reg (BridgeCode.header d)=.ptr (W.roots d)
  pivot : t.reg 49=.ptr (W.room p true)
  oldRooms : ∀q∈upperVertices I.points,Room t.heap W.loc W.room q
  index : Image t.heap I W.room addr I.eventSet
  distinctRooms : Set.InjOn (fun q => W.room q false) I.points
  oldRows : ∀r∈lost,NativePartners.Linked t.heap W.loc I.left.toFinset I.right.toFinset false r.1 (atColumn ((I.replace d p L).side (!d)).toFinset r.2)
  packets : ∀g z,z∈remaining I (I.replace d p L) p g → ∃P : Packet W I d g z addr L.length,P.At t
  pivotPrivate : ∀z∈finiteIncident I p false,W.loc p≠addr z
  contacts : ∀g z,z∈remaining I (I.replace d p L) p g → ∃c,Contacts t.heap W.loc W.room g (RequestQueue.partner I z) c ∧
    ∀b y,y∈remaining I (I.replace d p L) p b → c.addr≠addr y
  lostColumns : ∀r∈lost,Column t.heap r

theorem finite_phase {I : Inputs} {d p L} (ok : I.Legal) (edit : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L)) {W : Context} {s : Mem} {lost born : List Row} {addr : Tagged→ℕ}
    (delta : AddressedDelta I (I.replace d p L) s lost born (!d)) (input : FiniteInput W I d p L addr s lost born) :
    let J := I.replace d p L
    ∃(w : Mem) (qs : List Ticket),(finitePhase d).Runs s w (phaseCost d L.length) s.size ∧ Scheduled W I J p w qs ∧
      (∀q∈qs,q.id∈addresses born ∨ ∃g,q.tagged∈remaining I J p g ∧ q.id=addr q.tagged) ∧
      Image w.heap I W.room addr (I.eventSet \ EventIndex.removeTags I J p) ∧ w.heap.keys=s.heap.keys ∧
      Links w.heap 4 (addresses lost) .nil ∧ (∀r∈lost,∀f : Fin 9,f∈[2,3,4] → read w.heap r.1 f=read s.heap r.1 f) ∧
      (∀j f,((∀g z,z∈remaining I J p g → j≠addr z) ∨ f∉[2,3,4,5,6]) →
        ((∀q∈I.points,j≠W.room q false) ∨ f∉[5,6]) → read w.heap j f=read s.heap j f) ∧
      ∀k : Reg,k∉[22,23,30,31,32,36,37,48,65,66,67,68,69,70,71,72,73,74,75] → w.reg k=s.reg k := by
  let J := I.replace d p L
  let S := (J.side (!d)).toFinset
  let gone := (labelled S lost).map Prod.snd
  let E := RequestQueue.partner I
  have pivotM := mem_upperChain.mp edit.exposed
  obtain ⟨old,archive,index⟩ := input.index.pivot ok gp ex (upperVertices_subset _ pivotM)
  let o (g : Bool) := kept J (old g)
  have active (g z) : z∈o g ↔ z∈remaining I J p g := by rw [kept_mem,archive g z,remaining,Finset.mem_inter]
  obtain ⟨v,qs,run,scheduled,origin,keys,write,slots,regs⟩ := schedule ok edit gp gp' ex ex' delta input.points input.supports input.stream
    input.nil_ input.zero input.sources input.header addr input.unique input.located old archive input.pivot (input.oldRooms p pivotM).second index
    (fun g z mz now => input.packets g z (Finset.mem_inter.mpr ⟨(archive g z).mp mz,now⟩)) (fun z hz => input.pivotPrivate z ((archive false z).mp hz))
  have roomOff (q) (f : Bool) (g z) (mz : z∈remaining I J p g) : W.room q f≠addr z := by
    obtain ⟨P,res⟩ := input.packets g z mz
    exact res.private_ q f
  have fields (q) (g : Bool) (f) := write (W.room q g) f (.inl (roomOff q g))
  have public_ (j) (f : Fin 9) (out : f∉[2,3,4,5,6]) := write j f (.inr out)
  have view : Image v.heap I W.room addr I.eventSet := input.index.frame (fun q _ g => fields q false (incidentField g))
  have tags (z) : z∈gone ↔ ∃r∈lost,atColumn S r.2=z := by simp [gone,labelled,Function.comp_def]
  have before_ (z) (mz : z∈gone) : z∈I.eventSet ∧ z.tag=.finite ∧ z∉J.eventSet := by
    have past := Finset.mem_sdiff.mp (delta.lostLabels ▸ List.mem_toFinset.mpr mz)
    have was := Finset.mem_filter.mp past.1
    exact ⟨was.1,was.2,fun now => past.2 (Finset.mem_filter.mpr ⟨now,was.2⟩)⟩
  have off (z) (mz : z∈gone) (g y) (member : y∈remaining I J p g) : addr z≠addr y := by
    intro same
    have ma := Finset.mem_inter.mp member
    exact (before_ z mz).2.2 (input.unique (before_ z mz).1 (Finset.mem_filter.mp ma.1).1 same ▸ ma.2)
  have stored (e) (me : e∈EndpointIndex.Entries I W.loc W.room addr gone) : EndpointIndex.Stored v.heap e := by
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp me
    obtain ⟨r,mr,rz⟩ := (tags z).mp mz
    have row := input.oldRows r mr
    rw [show atColumn ((I.replace d p L).side (!d)).toFinset r.2=z from rz,input.located r mr,show atColumn ((I.replace d p L).side (!d)).toFinset r.2=z from rz] at row
    have prior := EndpointIndex.stored_of_linked ok gp ex (before_ z mz).1 row input.oldRooms
    refine ⟨⟨(write _ 2 (.inl (off z mz))).trans prior.ends.1,(write _ 3 (.inl (off z mz))).trans prior.ends.2⟩,
      (public_ _ 7 (by decide)).trans prior.leftFirst,(fields _ true 3).trans prior.outgoing,
      (public_ _ 7 (by decide)).trans prior.rightFirst,(fields _ true 3).trans prior.incoming,keys ▸ prior.liveLeft,keys ▸ prior.liveRight⟩
  have encounters (g z) (mz : z∈o g) : EndpointIndex.pivotEnd g (E z)=p ∧ ∃c,Contacts v.heap W.loc W.room g (E z) c := by
    obtain ⟨c,prior,distinct⟩ := input.contacts g z ((active g z).mp mz)
    have inc := Finset.mem_inter.mp ((active g z).mp mz)
    obtain ⟨on_,tag,_⟩ := Finset.mem_filter.mp inc.1
    have end_ := (EndpointIndex.incident_iff ok gp ex on_ tag).mp inc.1
    exact ⟨end_,c,⟨(fields _ true 3).trans prior.mate,(fields _ g 2).trans prior.contact,(write _ 2 (.inl distinct)).trans prior.back,
      ⟨(public_ _ 7 (by decide)).trans prior.other.first,(fields _ true 3).trans prior.other.second,fun f => keys ▸ prior.other.resident f⟩,
      keys ▸ prior.live⟩⟩
  have ids : gone.map addr=addresses lost := by
    simp only [gone,addresses,labelled,List.map_map,Function.comp_def]
    exact List.map_congr_left fun r m => (input.located r m).symm
  have oldField (r) (m : r∈lost) (f) : read v.heap r.1 f=read s.heap r.1 f := by
    apply write _ _ (.inl _)
    rw [input.located r m]
    exact off _ ((tags _).mpr ⟨r,m,rfl⟩)
  have lostLinks := delta.lostLinks.copy (fun j m => by obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m; exact oldField r mr 4)
  obtain ⟨w,clear,heap,keep⟩ := EndpointIndex.purge_run v p W.loc W.room addr gone o
    ((regs 5 (by decide)).trans input.nil_) ((regs 19 (by decide)).trans input.zero) (ids ▸ (regs 42 (by decide)).trans delta.lostHead)
    (ids ▸ lostLinks) stored slots ((regs 49 (by decide)).trans input.pivot) encounters
  let del := gone++(o false).toList++(o true).toList
  let rows := EndpointIndex.Entries I W.loc W.room addr del
  have kW : w.heap.keys=v.heap.keys := heap ▸ EndpointIndex.fold_keys false v.heap rows
  have live (e) (m : e∈rows) : EndpointIndex.Live v.heap e := by
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    rcases List.mem_append.mp mz with zl|zr
    · rcases List.mem_append.mp zl with gone_|zl
      · exact (stored _ (List.mem_map_of_mem (f:=fun z => EndpointIndex.entry W.loc W.room (addr z) (E z)) gone_)).live
      · obtain ⟨_,c,rc⟩ := encounters false z (Option.mem_toList.mp zl)
        exact ⟨rc.other.resident false,rc.live⟩
    · obtain ⟨_,c,rc⟩ := encounters true z (Option.mem_toList.mp zr)
      exact ⟨rc.live,rc.other.resident false⟩
  have untouched (j) (f : Fin 9) (safe : (∀q∈I.points,j≠W.room q false) ∨ f∉[5,6]) : read w.heap j f=read v.heap j f := by
    rw [heap]
    apply EndpointIndex.fold_miss false _ _ _ _ live
    rintro e m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    rcases safe with addr_|field_
    · have fromSlot (g) (mem : z∈(o g).toList) : z∈I.eventSet :=
        (Finset.mem_filter.mp (Finset.mem_inter.mp ((active g z).mp (Option.mem_toList.mp mem))).1).1
      have oldTag : z∈I.eventSet := by
        rcases List.mem_append.mp mz with l|r
        · exact (List.mem_append.mp l).elim (fun m => (before_ z m).1) (fromSlot false)
        · exact fromSlot true r
      have edge := (RequestQueue.partner_spec ok gp ex oldTag).1
      exact fun h => h.elim (fun a => addr_ _ (upperVertices_subset _ edge.1) a.1)
        (fun a => addr_ _ (upperVertices_subset _ edge.2.1) a.1)
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at field_
      simp [EndpointIndex.hit,incidentField,field_]
  have ready : Scheduled W I J p w qs := by
    refine ⟨?_,(keep 36 (by decide)).trans scheduled.head_,scheduled.links.copy (fun j _ => untouched j 4 (.inr (by decide))),
      scheduled.ids,scheduled.tags,scheduled.issued,scheduled.complete⟩
    intro q m
    have prev := scheduled.valid q m
    apply prev.keep kW
    intro j f hit
    rcases hit with ⟨rfl,_⟩|⟨i,⟨_,rfl⟩|⟨_,rfl|rfl⟩⟩
    · exact untouched _ _ (.inl (fun u _ eq => prev.private_ u false eq.symm))
    all_goals exact untouched _ _ (.inr (by decide))
  have n : gone.length≤12 := by simpa [gone,labelled,addresses] using delta.count ok edit gp gp' ex ex'
  have budget := Nat.mul_le_mul_left ((EndpointIndex.advance false 4).cost+2) n
  refine ⟨w,qs,(Routine.seq_runs 5 run clear).mono (by unfold phaseCost EndpointIndex.purgeCost;omega) (by simp [Store.size,keys]),ready,origin,
    heap ▸ EndpointIndex.purge_represents ok gp ex input.distinctRooms gone o view delta.lostLabels active stored (fun g z mz => (encounters g z mz).2),
    kW.trans keys,lostLinks.copy (fun j _ => untouched j 4 (.inr (by decide))),?_,?_,?_⟩
  · intro r mr f m
    exact (untouched r.1 f (.inr (by rcases (by simpa using m : f=2 ∨ f=3 ∨ f=4) with rfl|rfl|rfl <;> decide))).trans (oldField r mr f)
  · intro j f a b;exact (untouched j f b).trans (write j f a)
  · intro k safe
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
    exact (keep k (by simp [safe])).trans (regs k (by simp [safe]))

end DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
