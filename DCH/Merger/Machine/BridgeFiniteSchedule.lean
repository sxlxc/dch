module

public import DCH.Merger.Machine.BridgeBatchCoverage
public import DCH.Merger.Machine.BridgeFiniteBirths
public import DCH.Merger.Machine.CertificateFullDelta
public import DCH.Merger.Machine.CertificateIndexCall

/-! Form the finite repair queue from the actual difference stream and the
two old incident slots. Joining the field-four lists touches at most two rows. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch
open PointerMachine FingerTree.Code SourceSplice CertificateDifference CertificateEventDelta Overlay
open FiniteQueue (Ticket)
open scoped Classical

def remaining (I J : Inputs) (p : Point) (first : Bool) :=
  finiteIncident I p first ∩ J.eventSet

theorem finite_schedule {I J : Inputs} {p : Point} {z : Tagged} :
    z∈(requests I J p).filter (fun e => e.tag=.finite) ↔
    z∈finiteTags J \ finiteTags I ∨ z∈remaining I J p false ∨ z∈remaining I J p true := by
  simp only [requests,remaining,finiteIncident,finiteTags,Finset.mem_filter,Finset.mem_sdiff,
    Finset.mem_union,Finset.mem_inter,Bool.false_eq_true,ite_false,ite_true]
  constructor
  · rintro ⟨(born|⟨⟨a,b⟩,e,h,hit⟩),tag⟩
    · exact .inl ⟨⟨born.1,tag⟩,fun m => born.2 m.1⟩
    · rcases hit with lhs|rhs
      · exact .inr (.inr ⟨⟨a,tag,e,h,lhs⟩,b⟩)
      · exact .inr (.inl ⟨⟨a,tag,e,h,rhs⟩,b⟩)
  · rintro (⟨⟨b,tag⟩,old⟩|⟨⟨a,tag,e,h,rhs⟩,b⟩|⟨⟨a,tag,e,h,lhs⟩,b⟩)
    · exact ⟨.inl ⟨b,fun a => old ⟨a,tag⟩⟩,tag⟩
    · exact ⟨.inr ⟨⟨a,b⟩,e,h,.inr rhs⟩,tag⟩
    · exact ⟨.inr ⟨⟨a,b⟩,e,h,.inl lhs⟩,tag⟩

theorem remaining_disjoint (I J : Inputs) (p : Point) : Disjoint (remaining I J p false) (remaining I J p true) := by
  apply Finset.disjoint_left.mpr
  intro z az bz
  obtain ⟨_,_,e,ea,rhs⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp az).1
  obtain ⟨_,_,f,fa,lhs⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp bz).1
  have eq := event_edge_unique upperVertex_x_injective ea.1 fa.1 z.tag ea.2.1 fa.2.1
  change e=f at eq
  subst f
  change e.2=p at rhs
  change e.1=p at lhs
  exact (ne_of_lt ea.1.2.2.1) (congrArg Prod.fst (lhs.trans rhs.symm))

def attach (i : Reg) : Code := .branch (.equal i 5) .skip
  (.seq (putField i 4 36) (assign (.copy i 36)))

def queueHead (q : Option Ticket) := (q.map (fun t => Word.ptr t.id)).getD .nil

def joinTickets : Code := .seq (assign (.copy 20 36)) (.seq (attach 66) (attach 67))

theorem attach_exec (s : Mem) (i : Reg) (q : Option Ticket) (qs : List Ticket)
    (nil_ : s.reg 5=.nil) (slot : s.reg i=queueHead q) (head_ : s.reg 36=nextAt (FiniteQueue.ids qs) .nil)
    (links : Links s.heap 4 (FiniteQueue.ids qs) .nil) (live : ∀a∈q,a.id∈s.heap.keys)
    (away : ∀a∈q,a.id∉FiniteQueue.ids qs) :
    ∃t,(attach i).exec s=some t ∧ t.heap.keys=s.heap.keys ∧
      t.reg 36=nextAt (FiniteQueue.ids (q.toList++qs)) .nil ∧ Links t.heap 4 (FiniteQueue.ids (q.toList++qs)) .nil ∧
      (∀j f,j∉q.toList.map Ticket.id ∨ f≠4 → read t.heap j f=read s.heap j f) ∧ ∀k,k≠36 → t.reg k=s.reg k := by
  cases q with
  | none =>
    exact ⟨s,by simp [attach,Script.exec,Comparison.target,slot,queueHead,nil_],rfl,head_,links,fun _ _ _ => rfl,fun _ _ => rfl⟩
  | some a =>
    have at_ : s.reg i=.ptr a.id := slot
    have in_ := live a rfl
    let m : Mem := {s with heap:=setField s.heap a.id 4 (s.reg 36)}
    have wrote : (putField i 4 36).exec s=some m := putField_exec at_ in_
    let t := m.put 36 (.ptr a.id)
    have copied : (assign (.copy i 36) : Code).exec m=some t := by simp [assign,Script.exec,Atom.exec,Assignment.eval,m,t,at_]
    have frame_ (j) (f : Fin 9) (h : j≠a.id ∨ f≠4) : read t.heap j f=read s.heap j f := by
      simp [t,m,Store.put,set_read in_,not_and_or.mpr h]
    refine ⟨t,by simp [attach,Script.exec,Comparison.target,at_,nil_,wrote,copied],set_keys ..,
      by simp [t,FiniteQueue.ids,nextAt,Store.put],⟨?_,links.copy (fun j h => frame_ j 4 (.inl (fun eq => away a rfl (eq ▸ h))))⟩,?_,fun _ ne => Function.update_of_ne ne ..⟩
    · simp [t,m,set_read in_,head_,Store.put,FiniteQueue.ids]
    · simpa using frame_


theorem TicketAt.tag_column {W J q h} (v : TicketAt W J q h)
    (pts : (W.xs false).map Cell.point=UpperChain (J.side false).toFinset) :
    q.tagged=atColumn (J.side false).toFinset q.x := by
  have within : q.proposal.a.point.1<q.x ∧ q.x<q.proposal.b.point.1 := v.meet.1.1
  have adj := CrossingRoute.source_adj pts v.source.left (within.1.trans within.2)
  exact congrArg (fun y => finiteTag (q.x,y)) (edge_roof adj ⟨within.1.le,within.2.le⟩).symm

theorem ticket_ids {W J h} {qs : List Ticket} (valid : ∀q∈qs,TicketAt W J q h)
    (pts : (W.xs false).map Cell.point=UpperChain (J.side false).toFinset)
    (once : (qs.map Ticket.tagged).Nodup) : (FiniteQueue.ids qs).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp once)
  intro a b ma mb ne eq
  have one := valid a ma
  have two := valid b mb
  exact ne ((one.tag_column pts).trans ((congrArg (atColumn _) (one.column.unique two.column eq)).trans (two.tag_column pts).symm))

def slotTags (q : Option Ticket) := (q.toList.map Ticket.tagged).toFinset

structure Scheduled (W : Context) (I J : Inputs) (p : Point) (s : Mem) (qs : List Ticket) : Prop where
  valid : ∀q∈qs,TicketAt W J q s.heap
  head_ : s.reg 36=nextAt (FiniteQueue.ids qs) .nil
  links : Links s.heap 4 (FiniteQueue.ids qs) .nil
  ids : (FiniteQueue.ids qs).Nodup
  tags : (qs.map Ticket.tagged).Nodup
  issued : ∀q∈qs,q.tagged∈requests I J p
  complete : ∀z∈requests I J p,z.tag=.finite → ∃q∈qs,q.tagged=z

private theorem separate_slot (a : Option Ticket) (xs : List Ticket)
    (apart : Disjoint (slotTags a) (xs.map Ticket.tagged).toFinset) (nd : (xs.map Ticket.tagged).Nodup) :
    ((a.toList++xs).map Ticket.tagged).Nodup := by
  cases a with
  | none => exact nd
  | some a =>
    apply List.nodup_cons.mpr
    exact ⟨fun h => Finset.disjoint_left.mp apart (by simp [slotTags]) (List.mem_toFinset.mpr h),nd⟩

theorem join_tickets {I J : Inputs} {p : Point} {W : Context} (s : Mem) (a b : Option Ticket) (qs : List Ticket)
    (pts : (W.xs false).map Cell.point=UpperChain (J.side false).toFinset)
    (nil_ : s.reg 5=.nil) (l : s.reg 66=queueHead a) (r : s.reg 67=queueHead b)
    (head_ : s.reg 20=nextAt (FiniteQueue.ids qs) .nil) (links : Links s.heap 4 (FiniteQueue.ids qs) .nil)
    (born : (qs.map Ticket.tagged).toFinset=finiteTags J \ finiteTags I) (once : (qs.map Ticket.tagged).Nodup)
    (lhs : slotTags a=remaining I J p false) (rhs : slotTags b=remaining I J p true)
    (valid : ∀q∈b.toList++(a.toList++qs),TicketAt W J q s.heap) :
    ∃t,(joinTickets.code 5).Runs s t joinTickets.cost s.size ∧ Scheduled W I J p t (b.toList++(a.toList++qs)) ∧
      t.heap.keys=s.heap.keys ∧ (∀j f,j∉(a.toList++b.toList).map Ticket.id ∨ f≠4 → read t.heap j f=read s.heap j f) ∧
      ∀k,k≠36 → t.reg k=s.reg k := by
  let all_ := b.toList++(a.toList++qs)
  have apart (o : Option Ticket) (g : Bool) (names : slotTags o=remaining I J p g) :
      Disjoint (slotTags o) (qs.map Ticket.tagged).toFinset := by
    rw [names,born]
    apply Finset.disjoint_left.mpr
    intro z old birth
    obtain ⟨in_,fin,_⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp old).1
    exact (Finset.mem_sdiff.mp birth).2 (Finset.mem_filter.mpr ⟨in_,fin⟩)
  have joined := separate_slot a qs (apart a false lhs) once
  have both : (all_.map Ticket.tagged).Nodup := by
    apply separate_slot b _ _ joined
    rw [List.map_append,List.toFinset_append,Finset.disjoint_union_right]
    exact ⟨by change Disjoint (slotTags b) (slotTags a); rw [rhs,lhs]; exact (remaining_disjoint I J p).symm,apart b true rhs⟩
  have uniq := ticket_ids valid pts both
  have mapped : (b.toList.map Ticket.id++(a.toList.map Ticket.id++FiniteQueue.ids qs)).Nodup := by
    simpa only [FiniteQueue.ids,List.map_append] using uniq
  have uniqA : (a.toList.map Ticket.id).Disjoint (FiniteQueue.ids qs) := fun _ ma mb =>
    (List.nodup_append.mp (List.nodup_append.mp mapped).2.1).2.2 _ ma _ mb rfl
  have uniqB : (b.toList.map Ticket.id).Disjoint (FiniteQueue.ids (a.toList++qs)) := by
    intro j mb ma
    exact (List.nodup_append.mp mapped).2.2 _ mb _ (by simpa only [FiniteQueue.ids,List.map_append] using ma) rfl
  let m := s.put 36 (s.reg 20)
  have cp : (assign (.copy 20 36) : Code).exec s=some m := rfl
  have aMem {q} (m : q∈a) : q∈all_ := List.mem_append_right _ (List.mem_append_left _ (Option.mem_toList.mpr m))
  have bMem {q} (m : q∈b) : q∈all_ := List.mem_append_left _ (Option.mem_toList.mpr m)
  obtain ⟨u,pa,keys,first,chain,fa,ka⟩ := attach_exec m 66 a qs nil_ l (by simpa [m,Store.put] using head_) links
    (fun q h => (valid q (aMem h)).owned) (fun q h => uniqA (List.mem_map_of_mem (f:=Ticket.id) (Option.mem_toList.mpr h)))
  obtain ⟨t,pb,keys',first',chain',fb,kb⟩ := attach_exec u 67 b _ ((ka _ (by decide)).trans nil_) ((ka _ (by decide)).trans r)
    first chain (fun q h => keys ▸ (valid q (bMem h)).owned) (fun q h => uniqB (List.mem_map_of_mem (f:=Ticket.id) (Option.mem_toList.mpr h)))
  have frame_ (j) (f : Fin 9) (safe : j∉(a.toList++b.toList).map Ticket.id ∨ f≠4) :
      read t.heap j f=read s.heap j f := by
    simp only [List.map_append,List.mem_append,not_or] at safe
    exact (fb j f (safe.imp And.right id)).trans (fa j f (safe.imp And.left id))
  have allKeys : t.heap.keys=s.heap.keys := keys'.trans keys
  have names : (all_.map Ticket.tagged).toFinset=(requests I J p).filter (fun z => z.tag=.finite) := by
    ext z
    unfold slotTags at lhs rhs
    simp only [all_,List.map_append,List.toFinset_append,lhs,rhs,born,Finset.mem_union,finite_schedule]
    tauto
  refine ⟨t,(Script.sound _ 5 (show joinTickets.exec s=some t by simp [joinTickets,Script.exec,cp,pa,pb])).1,
    ⟨?_,first',chain',uniq,both,?_,?_⟩,allKeys,frame_,fun k ne => (kb k ne).trans ((ka k ne).trans (Function.update_of_ne ne ..))⟩
  · intro q mem
    apply (valid q mem).keep allKeys
    intro j f reads
    apply frame_ j f (.inr _)
    rcases reads with ⟨_,f⟩|⟨i,⟨_,rfl⟩|⟨_,rfl|rfl⟩⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at f
      rcases f with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    all_goals decide
  · intro q mem
    exact (Finset.mem_filter.mp (names ▸ List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Ticket.tagged) mem))).1
  · intro z hz tag
    exact List.mem_map.mp (List.mem_toFinset.mp (names.symm ▸ Finset.mem_filter.mpr ⟨hz,tag⟩))


/-- The difference pass provides the linked list of births. The only
additional geometric descriptors needed are the two surviving incident
slots. No scan or reconstruction of the birth list occurs at this boundary. -/
theorem schedule_extracted {I J : Inputs} {p : Point} {W : Context} {s before t : Mem} {oldRows : List Row} {ps : List Proposal} {lost}
    (delta : Queues s before (J.side false).toFinset oldRows (produced ps) lost (finiteTags J \ finiteTags I))
    (newLinks : Links t.heap 4 (addresses (changed (produced ps) oldRows)) .nil) (birthHead : t.reg 20=before.reg 20)
    (pts : (W.xs false).map Cell.point=UpperChain (J.side false).toFinset)
    (src : ∀q∈ps,Sweep.SourcePair (W.xs false) (W.xs true) q) (stored : ∀q∈ps,q.Stored t.heap)
    (priv : ∀q∈ps,∀x∈upperVertices J.points,q.row≠W.loc x) (rooms : ∀q∈ps,∀x g,W.room x g≠q.row)
    (rows : Stream t.heap (produced ps)) (a b : Option Ticket) (nul : t.reg 5=.nil)
    (l : t.reg 66=queueHead a) (r : t.reg 67=queueHead b)
    (lhs : slotTags a=remaining I J p false) (rhs : slotTags b=remaining I J p true)
    (alive : ∀q∈a.toList++b.toList,TicketAt W J q t.heap) :
    ∃(v : Mem) (qs : List Ticket),(joinTickets.code 5).Runs t v joinTickets.cost t.size ∧ Scheduled W I J p v qs ∧
      v.heap.keys=t.heap.keys ∧ (∀j f,j∉(a.toList++b.toList).map Ticket.id ∨ f≠4 → read v.heap j f=read t.heap j f) ∧
      ∀k,k≠36 → v.reg k=t.reg k := by
  obtain ⟨qs,ids,tags,valid⟩ := FiniteQueue.tickets_from_rows (W:=W.toWorld) (J:=J) (oldRows:=oldRows) pts src stored priv rows
  have inProp (q : Ticket) (mq : q∈qs) : ∃k∈ps,k.row=q.id := by
    have in_ : q.id∈FiniteQueue.ids qs := List.mem_map_of_mem mq
    have m : q.id∈addresses (changed (produced ps) oldRows) := ids ▸ in_
    obtain ⟨row,mem,id⟩ := List.mem_map.mp m
    have all_ : row∈produced ps := ((sublist_minus _ _).trans (unique_sublist _)).subset (List.mem_reverse.mp mem)
    obtain ⟨k,mk,hit⟩ := List.mem_filterMap.mp (List.mem_reverse.mp all_)
    exact ⟨k,mk,(k.hit_iff.mp hit).1.symm.trans id⟩
  have inQueue (q : Ticket) (m : q∈qs) : TicketAt W J q t.heap := by
    obtain ⟨k,mk,id⟩ := inProp q m
    have v := valid q m
    exact ⟨v.stored,v.column,v.meet,v.source,Finmap.mem_of_lookup_eq_some (fetch v.stored.a).choose_spec.1,fun x g => id ▸ rooms k mk x g⟩
  obtain ⟨v,run,plan,keys,same,regs⟩ := join_tickets (I:=I) (J:=J) (p:=p) (W:=W) t a b qs pts nul l r (ids ▸ birthHead.trans delta.newHead)
    (ids ▸ newLinks) (tags ▸ delta.freshLabels) (tags ▸ delta.freshOnce) lhs rhs (by
      intro q m;rcases List.mem_append.mp m with mb|ma
      · exact alive q (List.mem_append_right _ mb)
      · rcases List.mem_append.mp ma with ma|mq;exact alive q (List.mem_append_left _ ma);exact inQueue q mq)
  exact ⟨v,_,run,plan,keys,same,regs⟩

end DCH.Merger.Physical.BridgeCode.RepairBatch
