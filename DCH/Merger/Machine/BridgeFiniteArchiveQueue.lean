module

public import DCH.Merger.Machine.BridgeFiniteIncidentScan

/-! Schedule the entire finite bridge phase from a local certificate
difference and the old two-sided incidence index on the pivot. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch
open PointerMachine FingerTree.Code SourceSplice CertificateDifference CertificateEventDelta Overlay
open FiniteQueue (Ticket)
open scoped Classical

theorem retired_finite {I J : Inputs} {s t : Mem} {S xs ys born}
    (delta : Queues s t S xs ys (finiteTags I \ finiteTags J) born)
    (addr : Tagged→ℕ) (unique : Set.InjOn addr I.eventSet)
    (located : ∀r∈changed xs ys,r.1=addr (atColumn S r.2)) :
    ∀z∈I.eventSet,z.tag=.finite → (addr z∈addresses (changed xs ys) ↔ z∉J.eventSet) := by
  have labels := delta.lostLabels
  simp only [labelled,List.map_map,Function.comp_def] at labels
  intro z mz tag
  constructor
  · intro m
    obtain ⟨r,mr,eq⟩ := List.mem_map.mp m
    have lost := Finset.mem_sdiff.mp (labels ▸ List.mem_toFinset.mpr (List.mem_map_of_mem (f:=fun r : Row => atColumn S r.2) mr))
    have id := unique (Finset.mem_filter.mp lost.1).1 mz ((located r mr).symm.trans eq)
    exact fun now => lost.2 (id ▸ Finset.mem_filter.mpr ⟨now,tag⟩)
  · intro m
    have lost : z∈finiteTags I \ finiteTags J := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨mz,tag⟩,fun h => m (Finset.mem_filter.mp h).1⟩
    obtain ⟨r,mr,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (labels.symm ▸ lost))
    exact List.mem_map.mpr ⟨r,mr,(located r mr).trans (congrArg addr eq)⟩

theorem retired_length {I : Inputs} {d p L} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L))
    {s t : Mem} {S xs ys born} (delta : Queues s t S xs ys (finiteTags I \ finiteTags (I.replace d p L)) born) :
    (addresses (changed xs ys)).length≤12 := by
  let J := I.replace d p L
  have sub : finiteTags I \ finiteTags J ⊆ I.eventSet \ J.eventSet := by
    intro z hz
    obtain ⟨old,new_⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨m,tag⟩ := Finset.mem_filter.mp old
    exact Finset.mem_sdiff.mpr ⟨m,fun h => new_ (Finset.mem_filter.mpr ⟨h,tag⟩)⟩
  have cnt := congrArg Finset.card delta.lostLabels
  rw [List.toFinset_card_of_nodup delta.lostOnce] at cnt
  simp only [labelled,List.length_map] at cnt
  rw [addresses,List.length_map,cnt]
  exact (Finset.card_le_card sub).trans (legal.tagged_damage ok gp gp' ex ex').1

theorem surviving_ticket {I J : Inputs} {p : Point} {W : Context} {h : Storage}
    (g : Bool) (row : Option Tagged) (addr : Tagged→ℕ) (ids : List ℕ)
    (old : ∀z,z∈row ↔ z∈finiteIncident I p g)
    (lost : ∀z∈I.eventSet,z.tag=.finite → (addr z∈ids ↔ z∉J.eventSet))
    (updated : ∀z∈row,z∈J.eventSet → ∃q : Ticket,q.id=addr z ∧ q.tagged=z ∧ TicketAt W J q h) :
    ∃q : Option Ticket,queueHead q=without ids (name (row.map addr)) ∧ slotTags q=remaining I J p g ∧
      ∀a∈q,TicketAt W J a h := by
  have mem (z) : z∈remaining I J p g ↔ z∈row ∧ z∈J.eventSet := by
    rw [remaining,Finset.mem_inter,old]
  cases row with
  | none =>
    exact ⟨none,(without_nil ids).symm,Finset.ext (fun z => by simp [slotTags,mem]),by simp⟩
  | some z =>
    obtain ⟨mz,tag,_⟩ := Finset.mem_filter.mp ((old z).mp rfl)
    have hit := lost z mz tag
    by_cases now : z∈J.eventSet
    · obtain ⟨q,id,tg,v⟩ := updated z rfl now
      have free : addr z∉ids := fun h => hit.mp h now
      refine ⟨some q,by simpa [queueHead,name,without,id] using free,Finset.ext (fun k => ?_),fun x m => (Option.mem_some_iff.mp m) ▸ v⟩
      rw [mem]
      simp only [slotTags,Option.toList_some,List.map_singleton,List.mem_toFinset,List.mem_singleton,Option.mem_some_iff,tg]
      exact ⟨fun eq => ⟨eq.symm,eq ▸ now⟩,fun h => h.1.symm⟩
    · exact ⟨none,by simp [queueHead,name,without,hit.mpr now],Finset.ext (fun k => by simp [slotTags,mem];aesop),by simp⟩

def scheduleFinite := Routine.seq (5 : Reg) (survivingRows.code 5) (joinTickets.code 5)

theorem schedule_finite {I : Inputs} {d p L} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L)) {W : Context} {s t : Mem} {xs : List Row} {ps : List Proposal}
    (delta : Queues s t ((I.replace d p L).side false).toFinset xs (produced ps) (finiteTags I \ finiteTags (I.replace d p L))
      (finiteTags (I.replace d p L) \ finiteTags I))
    (pts : (W.xs false).map Cell.point=UpperChain ((I.replace d p L).side false).toFinset)
    (src : ∀q∈ps,Sweep.SourcePair (W.xs false) (W.xs true) q) (stored : ∀q∈ps,q.Stored t.heap)
    (priv : ∀q∈ps,∀x∈upperVertices (I.replace d p L).points,q.row≠W.loc x) (rooms : ∀q∈ps,∀x g,W.room x g≠q.row)
    (rows : Stream t.heap (produced ps)) (nul : t.reg 5=.nil)
    (addr : Tagged→ℕ) (unique : Set.InjOn addr I.eventSet)
    (located : ∀r∈changed xs (produced ps),r.1=addr (atColumn ((I.replace d p L).side false).toFinset r.2))
    (old : Bool→Option Tagged) (archive : ∀g z,z∈old g ↔ z∈finiteIncident I p g)
    (pivot : t.reg 49=.ptr (W.room p true)) (mate : read t.heap (W.room p true) 3=some (.ptr (W.room p false)))
    (index : ∀g,read t.heap (W.room p false) (incidentField g)=some (name ((old g).map addr)))
    (updated : ∀g z,z∈old g → z∈(I.replace d p L).eventSet →
      ∃q : Ticket,q.id=addr z ∧ q.tagged=z ∧ TicketAt W (I.replace d p L) q t.heap) :
    ∃(v : Mem) (qs : List Ticket),scheduleFinite.Runs t v (survivingRows.cost+1+joinTickets.cost) t.size ∧
      Scheduled W I (I.replace d p L) p v qs ∧ v.heap.keys=t.heap.keys ∧
      (∀j f,(∀g z,z∈old g → z∈(I.replace d p L).eventSet → j≠addr z) ∨ f≠4 → read v.heap j f=read t.heap j f) ∧
      ∀k : Reg,k∉[36,48,65,66,67] → v.reg k=t.reg k := by
  let J := I.replace d p L
  let ids := addresses (changed xs (produced ps))
  have lost := retired_finite delta addr unique located
  obtain ⟨m,checked,h,l,r,keep⟩ := surviving_rows t (W.room p) _ ids pivot mate index nul delta.lostHead delta.lostLinks
    (retired_length ok legal gp gp' ex ex' delta)
  obtain ⟨a,la,ta,va⟩ := surviving_ticket false _ addr ids (archive false) lost (updated false)
  obtain ⟨b,lb,tb,vb⟩ := surviving_ticket true _ addr ids (archive true) lost (updated true)
  obtain ⟨v,qs,call,done_,keys,frame_,regs⟩ := schedule_extracted (p:=p) delta (h ▸ delta.newLinks) (keep 20 (by decide)) pts src (h ▸ stored) priv rooms (h ▸ rows) a b
    ((keep 5 (by decide)).trans nul) (l.trans la.symm) (r.trans lb.symm) ta tb (by
      intro q m_;rcases List.mem_append.mp m_ with m_|m_
      · exact h ▸ va q (Option.mem_toList.mp m_)
      · exact h ▸ vb q (Option.mem_toList.mp m_))
  refine ⟨v,qs,(Routine.seq_runs 5 checked call).mono le_rfl (by simp [Store.size,h]),done_,keys.trans (congrArg Finmap.keys h),?_,?_⟩
  · intro j f safe
    rw [←h];apply frame_;apply safe.imp _ id
    intro outside mem
    obtain ⟨q,mq,id⟩ := List.mem_map.mp mem
    have skip (g : Bool) (o : Option Ticket) (m : q∈o) (eq : queueHead o=without ids (name ((old g).map addr))) : False := by
      cases o with
      | none => cases m
      | some a =>
        obtain rfl : a=q := Option.mem_some_iff.mp m
        cases tag : old g with
        | none => simp [tag,queueHead,name,without] at eq
        | some z =>
          by_cases retired : addr z∈ids
          · simp [tag,queueHead,name,without,retired] at eq
          · obtain ⟨old_,finite_,_⟩ := Finset.mem_filter.mp ((archive g z).mp tag)
            have now : z∈J.eventSet := by_contra fun miss => retired ((lost z old_ finite_).mpr miss)
            exact outside g z tag now (id ▸ (by simpa [tag,queueHead,name,without,retired] using eq))
    exact (List.mem_append.mp mq).elim (fun ma => skip false a (Option.mem_toList.mp ma) la) (fun mb => skip true b (Option.mem_toList.mp mb) lb)
  · intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk
    exact (regs k hk.1).trans (keep k (by simp [hk]))

end DCH.Merger.Physical.BridgeCode.RepairBatch
