module

public import DCH.Merger.Machine.BridgeFiniteRestoreSlots
public import DCH.Merger.Machine.BridgeFiniteEventLists

/-! The native finite scheduling pass: read the pivot's two incident IDs,
discard retired pointers, rebuild each surviving ticket, and prepend them
to the real difference queue of births. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
open PointerMachine FingerTree.Code SourceSplice Capture RayScan Overlay CertificateDifference CertificateEventDelta
open FiniteQueue (Ticket)
open scoped Classical

def kept (J : Inputs) (o : Option Tagged) := o.filter (fun z => decide (z∈J.eventSet))

theorem kept_mem {J o z} : z∈kept J o ↔ z∈o ∧ z∈J.eventSet := by simp only [kept,Option.mem_filter_iff,decide_eq_true_eq]

private theorem kept_word {I J : Inputs} {p : Point} (g : Bool) (addr : Tagged→ℕ) (ids : List ℕ) (o : Option Tagged)
    (old : ∀z,z∈o ↔ z∈finiteIncident I p g) (gone : ∀z∈I.eventSet,z.tag=.finite → (addr z∈ids ↔ z∉J.eventSet)) :
    without ids (name (o.map addr))=name ((kept J o).map addr) := by
  cases o with
  | none => simp [kept,without_nil,name]
  | some z =>
    obtain ⟨seen,tag,_⟩ := Finset.mem_filter.mp ((old z).mp rfl)
    by_cases now : z∈J.eventSet
    · have away : addr z∉ids := fun m => (gone z seen tag).mp m now
      simp [kept,name,without,away,Option.filter,now]
    · have off := (gone z seen tag).mpr now
      simp [kept,name,without,off,Option.filter,now]

theorem at_column {J : Inputs} (ok : J.Legal) (gp : GeneralPosition J.points) (ex : exclusive J) {z : Tagged}
    (member : z∈J.eventSet) (tag : z.tag=.finite) : atColumn (J.side false).toFinset z.point.1=z := by
  have graph := ((finite_member ok gp ex true tag).mp member).1
  have ht := ((graph_roof (upperChain_increasing _) _).mp graph).2
  unfold atColumn
  have xy : (z.point.1,roof (UpperChain (J.side false).toFinset) z.point.1)=z.point := Prod.ext rfl ht.symm
  rw [xy];cases z;simp_all only [finiteTag]

def finiteRepair (d : Bool) : Routine R F :=
  .seq 5 (survivingRows.code 5) (.seq 5 (bothSlots d) (joinTickets.code 5))
def finiteCost (d : Bool) (n : ℕ) := survivingRows.cost+1+(slotsCost d n+1+joinTickets.cost)

theorem finiteCost_affine (d : Bool) (n : ℕ) :
    finiteCost d n=finiteCost d 0+((step false).cost+(step true).cost+4)*n := by
  unfold finiteCost slotsCost oneCost rebuildCost editedCost work
  ring

theorem finiteCost_linear (d : Bool) (n : ℕ) :
    finiteCost d n≤(max (finiteCost false 0) (finiteCost true 0)+(step false).cost+(step true).cost+4)*(1+n) := by
  rw [finiteCost_affine,Nat.mul_add,Nat.mul_one]
  have base : finiteCost d 0≤max (finiteCost false 0) (finiteCost true 0) := by cases d;exact le_max_left ..;exact le_max_right ..
  have gain := Nat.mul_le_mul_right n (show (step false).cost+(step true).cost+4≤max (finiteCost false 0) (finiteCost true 0)+(step false).cost+(step true).cost+4 by omega)
  omega

theorem schedule {I : Inputs} {d p L} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L)) {W : Context} {t : Mem} {lost born : List Row}
    (delta : AddressedDelta I (I.replace d p L) t lost born (!d))
    (points : ∀i,(W.xs i).map Cell.point=UpperChain ((I.replace d p L).side i).toFinset)
    (supports : ∀r∈born,BirthSupport W t.heap r) (stream : Stream t.heap born) (nul : t.reg 5=.nil) (zero : t.reg 19=.scalar 0)
    (sources : ∀i,Thread t.heap (W.roots i) (W.xs i)) (header_ : t.reg (header d)=.ptr (W.roots d))
    (addr : Tagged→ℕ) (unique : Set.InjOn addr I.eventSet)
    (located : ∀r∈lost,r.1=addr (atColumn ((I.replace d p L).side (!d)).toFinset r.2))
    (old : Bool→Option Tagged) (archive : ∀g z,z∈old g ↔ z∈finiteIncident I p g)
    (pivot : t.reg 49=.ptr (W.room p true)) (mate : read t.heap (W.room p true) 3=some (.ptr (W.room p false)))
    (index : ∀g,read t.heap (W.room p false) (incidentField g)=some (name ((old g).map addr)))
    (packets : ∀g z,z∈old g → z∈(I.replace d p L).eventSet → ∃P : Packet W I d g z addr L.length,P.At t)
    (private_ : ∀z∈old false,W.loc p≠addr z) :
    let J := I.replace d p L
    ∃(v : Mem) (qs : List Ticket),(finiteRepair d).Runs t v (finiteCost d L.length) t.size ∧ Scheduled W I J p v qs ∧
      (∀q∈qs,q.id∈addresses born ∨ ∃g,q.tagged∈remaining I J p g ∧ q.id=addr q.tagged) ∧
      v.heap.keys=t.heap.keys ∧
      (∀j f,(∀g z,z∈remaining I J p g → j≠addr z) ∨ f∉[2,3,4,5,6] → read v.heap j f=read t.heap j f) ∧
      (∀g : Bool,v.reg (if g then 67 else 66)=name ((kept J (old g)).map addr)) ∧
      ∀k : Reg,k∉[22,23,30,31,32,36,37,48,65,66,67,68,69,70,71,72,73,74] → v.reg k=t.reg k := by
  let J := I.replace d p L
  let ids := addresses lost
  let o (g : Bool) := kept J (old g)
  have listed (g z) : z∈o g ↔ z∈remaining I J p g := by rw [kept_mem,archive g z,remaining,Finset.mem_inter]
  have retired := delta.retired addr unique located
  obtain ⟨m,raw,h,l,r,reg⟩ := surviving_rows t (W.room p) _ ids pivot mate index nul delta.lostHead delta.lostLinks
    (delta.count ok legal gp gp' ex ex')
  have phys (g z) (mz : z∈o g) : ∃P : Packet W I d g z addr L.length,P.At m := by
    obtain ⟨was,now⟩ := kept_mem.mp mz
    obtain ⟨P,at_⟩ := packets g z was now
    exact ⟨P,⟨h ▸ at_.idx,h ▸ at_.first,h ▸ at_.last,h ▸ at_.pivot,
      h ▸ at_.guard_,h ▸ at_.column,at_.private_⟩⟩
  have heads (g : Bool) : m.reg (if g then 67 else 66)=name ((o g).map addr) := by
    cases g
    · exact l.trans (kept_word false addr ids _ (archive false) retired)
    · exact r.trans (kept_word true addr ids _ (archive true) retired)
  have ready : SlotsReady W I J p d L.length addr o m :=
    ⟨listed,phys,heads,points,h ▸ sources,(reg _ (by cases d <;> decide)).trans header_,(reg _ (by decide)).trans nul,(reg _ (by decide)).trans zero⟩
  obtain ⟨u,a,b,repair,held,changed_⟩ := two ready ok gp ex legal.result gp' ex' unique (fun z mz => private_ z (kept_mem.mp mz).1)
  obtain ⟨bs,idsB,tagsB,validB⟩ := births (W:=W) (J:=J) (!d) points stream supports
  have labels : (bs.map Ticket.tagged).toFinset=finiteTags J \ finiteTags I := by rw [tagsB];exact delta.freshLabels
  have good (k : Ticket) (mk : k∈bs) : TicketAt W J k m.heap := h ▸ validB k mk
  have fresh (k : Ticket) (mk : k∈bs) (g : Bool) (z : Tagged) (mz : z∈o g) : k.id≠addr z := by
    intro eq
    obtain ⟨P,res⟩ := phys g z mz
    have old_ := Finset.mem_filter.mp (Finset.mem_inter.mp ((listed g z).mp mz)).1
    have ze := at_column legal.result gp' ex' (kept_mem.mp mz).2 old_.2.1
    have tag : k.tagged=z := (good k mk).tag_column (points false) |>.trans ((congrArg (atColumn (J.side false).toFinset) ((good k mk).column.unique res.column eq)).trans ze)
    have born_ := Finset.mem_sdiff.mp (labels ▸ List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Ticket.tagged) mk))
    exact born_.2 (tag ▸ Finset.mem_filter.mpr ⟨old_.1,old_.2.1⟩)
  have valid (k) (mk : k∈bs) : TicketAt W J k u.heap := by
    apply changed_.ticket (good k mk)
    intro hit
    rcases List.mem_append.mp hit with off|off
    all_goals obtain ⟨z,mz,eq⟩ := List.mem_map.mp off
    · exact fresh k mk false z (Option.mem_toList.mp mz) eq.symm
    · exact fresh k mk true z (Option.mem_toList.mp mz) eq.symm
  have names (g) : slotTags (if g then b else a)=remaining I J p g := by
    ext z
    rw [←listed g z,←held.tags g]
    cases obj : (if g then b else a) <;> simp [slotTags,eq_comm]
  obtain ⟨v,join,scheduled,keys,field_,reg'⟩ := join_tickets u a b bs (points false)
    ((changed_.regs 5 (by decide)).trans ready.nul) held.ports.1 held.ports.2 (idsB ▸ ((changed_.regs 20 (by decide)).trans ((reg 20 (by decide)).trans delta.newHead)))
    (idsB ▸ delta.newLinks.copy (fun j _ => (changed_.field j 4 (.inr (by decide))).trans (congrArg (fun k => read k j 4) h)))
    labels (tagsB ▸ delta.freshOnce) (names false) (names true) (by
      intro k mem;rcases List.mem_append.mp mem with m|m
      · exact held.valid _ (List.mem_append_left _ m)
      · rcases List.mem_append.mp m with m|m
        · exact held.valid _ (List.mem_append_right _ m)
        · exact valid k m)
  have slot (g : Bool) (k : Ticket) (m : k∈(if g then b else a)) := member_id (held.ids g) (held.tags g) m
  have firstID (g : Bool) (k : Ticket) (m : k∈(if g then b else a)) : k.tagged∈remaining I J p g ∧ k.id=addr k.tagged :=
    ⟨(listed g k.tagged).mp (slot g k m).1,(slot g k m).2⟩
  have full := Routine.seq_runs 5 raw (Routine.seq_runs 5 repair join)
  refine ⟨v,_,full.mono le_rfl (by simp [Store.size,changed_.keys,h]),scheduled,?_,keys.trans (changed_.keys.trans (congrArg Finmap.keys h)),?_,?_,?_⟩
  · intro k m
    rcases List.mem_append.mp m with m|m
    · exact .inr ⟨true,firstID true k (Option.mem_toList.mp m)⟩
    · rcases List.mem_append.mp m with m|m
      · exact .inr ⟨false,firstID false k (Option.mem_toList.mp m)⟩
      · exact .inl (idsB ▸ List.mem_map_of_mem m)
  · intro j f safe
    have eqs : read v.heap j f=read u.heap j f := by
      apply field_ j f (safe.imp _ _)
      · intro off hit
        obtain ⟨k,m,eq⟩ := List.mem_map.mp hit
        rcases List.mem_append.mp m with m|m
        · have name := firstID false k (Option.mem_toList.mp m)
          exact off false k.tagged name.1 (eq.symm.trans name.2)
        · have name := firstID true k (Option.mem_toList.mp m)
          exact off true k.tagged name.1 (eq.symm.trans name.2)
      · exact fun off eq => off (by simp [eq])
    rw [eqs,←h]
    apply changed_.field j f (safe.imp _ _)
    · intro off hit;rcases List.mem_append.mp hit with m|m
      all_goals obtain ⟨z,mz,eq⟩ := List.mem_map.mp m
      · exact off false z ((listed false z).mp (Option.mem_toList.mp mz)) eq.symm
      · exact off true z ((listed true z).mp (Option.mem_toList.mp mz)) eq.symm
    · intro off;unfold supportFields;simp_all
  · intro g
    exact (reg' _ (by cases g <;> decide)).trans ((changed_.regs _ (by cases g <;> decide)).trans (ready.heads g))
  · intro k safe
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
    exact (reg' k (by simp [safe])).trans ((changed_.regs k (by simp [scratch,safe])).trans (reg k (by simp [safe])))

end DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
