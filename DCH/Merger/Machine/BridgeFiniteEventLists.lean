module

public import DCH.Merger.Machine.BridgeFiniteArchiveQueue

/-! The two physical outputs of a finite equality difference. Public row
addresses can differ from the occurrence addresses used during comparison.
Only new event rows need stored supporting source edges. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch
open PointerMachine FingerTree.Code SourceSplice CertificateDifference CertificateEventDelta Overlay
open FiniteQueue (Ticket)
open scoped Classical

structure AddressedDelta (I J : Inputs) (t : Mem) (lost born : List Row) (labelSide : Bool := false) : Prop where
  lostHead : t.reg 42=nextAt (addresses lost) .nil
  lostLinks : Links t.heap 4 (addresses lost) .nil
  newHead : t.reg 20=nextAt (addresses born) .nil
  newLinks : Links t.heap 4 (addresses born) .nil
  lostLabels : ((labelled (J.side labelSide).toFinset lost).map Prod.snd).toFinset=finiteTags I \ finiteTags J
  freshLabels : ((labelled (J.side labelSide).toFinset born).map Prod.snd).toFinset=finiteTags J \ finiteTags I
  lostOnce : ((labelled (J.side labelSide).toFinset lost).map Prod.snd).Nodup
  freshOnce : ((labelled (J.side labelSide).toFinset born).map Prod.snd).Nodup

theorem AddressedDelta.of_queues {I J : Inputs} {s t : Mem} {xs ys} {labelSide : Bool}
    (delta : Queues s t (J.side labelSide).toFinset xs ys (finiteTags I \ finiteTags J) (finiteTags J \ finiteTags I)) :
    AddressedDelta I J t (changed xs ys) (changed ys xs) labelSide :=
  ⟨delta.lostHead,delta.lostLinks,delta.newHead,delta.newLinks,delta.lostLabels,delta.freshLabels,delta.lostOnce,delta.freshOnce⟩

theorem AddressedDelta.retired {I J : Inputs} {t : Mem} {lost born labelSide} (delta : AddressedDelta I J t lost born labelSide)
    (addr : Tagged→ℕ) (unique : Set.InjOn addr I.eventSet) (located : ∀r∈lost,r.1=addr (atColumn (J.side labelSide).toFinset r.2)) :
    ∀z∈I.eventSet,z.tag=.finite → (addr z∈addresses lost ↔ z∉J.eventSet) := by
  have labels := delta.lostLabels
  simp only [labelled,List.map_map,Function.comp_def] at labels
  intro z mz tag
  constructor
  · intro m
    obtain ⟨r,mr,eq⟩ := List.mem_map.mp m
    have removed := Finset.mem_sdiff.mp (labels ▸ List.mem_toFinset.mpr (List.mem_map_of_mem (f:=fun r : Row => atColumn (J.side labelSide).toFinset r.2) mr))
    have id := unique (Finset.mem_filter.mp removed.1).1 mz ((located r mr).symm.trans eq)
    exact fun now => removed.2 (id ▸ Finset.mem_filter.mpr ⟨now,tag⟩)
  · intro m
    have gone : z∈finiteTags I \ finiteTags J := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨mz,tag⟩,fun h => m (Finset.mem_filter.mp h).1⟩
    obtain ⟨r,mr,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (labels.symm ▸ gone))
    exact List.mem_map.mpr ⟨r,mr,(located r mr).trans (congrArg addr eq)⟩

theorem AddressedDelta.count {I : Inputs} {d p L} (ok : I.Legal) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L)) {t : Mem} {lost born labelSide} (delta : AddressedDelta I (I.replace d p L) t lost born labelSide) :
    (addresses lost).length≤12 := by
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

def BirthSupport (W : Context) (h : Storage) (r : Row) :=
  ∃p : Proposal,p.row=r.1 ∧ p.Stored h ∧ p.edges.Meets r.2 ∧ Sweep.SourcePair (W.xs false) (W.xs true) p ∧ ∀x g,W.room x g≠p.row

theorem TicketAt.label {W J q h} (v : TicketAt W J q h) (labelSide : Bool)
    (pts : ∀g,(W.xs g).map Cell.point=UpperChain (J.side g).toFinset) :
    q.tagged=atColumn (J.side labelSide).toFinset q.x := by
  cases labelSide
  · exact v.tag_column (pts false)
  · have inside : q.proposal.c.point.1<q.x ∧ q.x<q.proposal.d.point.1 := v.meet.1.2
    have adjacent := CrossingRoute.source_adj (pts true) v.source.right (inside.1.trans inside.2)
    have eq := (edge_roof adjacent ⟨inside.1.le,inside.2.le⟩).symm
    exact congrArg (fun y => finiteTag (q.x,y)) (v.meet.2.1.trans eq)

theorem births {W : Context} {J : Inputs} {h : Storage} {born : List Row} (labelSide : Bool) (pts : ∀g,(W.xs g).map Cell.point=UpperChain (J.side g).toFinset)
    (stream : Stream h born) (supported : ∀r∈born,BirthSupport W h r) :
    ∃qs : List Ticket,FiniteQueue.ids qs=addresses born ∧ qs.map Ticket.tagged=(labelled (J.side labelSide).toFinset born).map Prod.snd ∧
      ∀q∈qs,TicketAt W J q h := by
  induction born with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons r rs ih =>
    obtain ⟨qs,ids,tags,typed⟩ := ih stream.2.2 (fun v m => supported v (.tail _ m))
    obtain ⟨p,eq,st,geo,src,priv⟩ := supported r List.mem_cons_self
    let q : Ticket := ⟨p,r.2⟩
    have at_ : TicketAt W J q h :=
      ⟨st,by change Column h (p.row,r.2);rw [eq];exact stream.1,geo,src,Finmap.mem_of_lookup_eq_some (fetch st.a).choose_spec.1,priv⟩
    refine ⟨q::qs,?_,?_,fun a m => (List.mem_cons.mp m).elim (fun e => e ▸ at_) (typed a)⟩
    · exact List.cons_eq_cons.mpr ⟨eq,ids⟩
    · exact List.cons_eq_cons.mpr ⟨at_.label labelSide pts,tags⟩

end DCH.Merger.Physical.BridgeCode.RepairBatch
