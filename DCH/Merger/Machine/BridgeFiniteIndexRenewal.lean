module

public import DCH.Merger.Machine.BridgeFiniteIndexRetirement
public import DCH.Merger.Machine.BridgeFinitePreparedQueue

/-! Connect physical retirement and publication of the endpoint index to
the geometric Replace delta. All newly represented slots use the event IDs
actually scheduled, including unchanged incident equalities. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.EndpointIndex
open PointerMachine FingerTree.Code SourceSplice Capture RayScan Overlay CertificateDifference
open FiniteQueue (Ticket)
open scoped Classical

private theorem finite_incident {I : Inputs} {p : Point} {z : Tagged} (fin : z.tag=.finite) :
    z∈EventIndex.incident I p ↔ z∈finiteIncident I p false ∨ z∈finiteIncident I p true := by
  simp only [EventIndex.incident,finiteIncident,Finset.mem_filter,fin,true_and,Bool.false_eq_true,ite_false,ite_true]
  constructor
  · rintro ⟨m,e,a,l|r⟩
    · exact .inr ⟨m,e,a,l⟩
    · exact .inl ⟨m,e,a,r⟩
  · rintro (⟨m,e,a,r⟩|⟨m,e,a,l⟩)
    · exact ⟨m,e,a,.inr r⟩
    · exact ⟨m,e,a,.inl l⟩

theorem purge_represents {I J : Inputs} {p : Point} {h : Storage} {loc room addr} (ok : I.Legal) (gp : GeneralPosition I.points)
    (ex : exclusive I) (inj : Set.InjOn (fun q => room q false) I.points)
    (lost : List Tagged) (o : Bool→Option Tagged)
    (old : Image h I room addr I.eventSet) (gone : lost.toFinset=finiteTags I \ finiteTags J)
    (kept : ∀g z,z∈o g ↔ z∈remaining I J p g) (st : ∀e∈Entries I loc room addr lost,Stored h e)
    (contacts : ∀g z,z∈o g → ∃c,Contacts h loc room g (RequestQueue.partner I z) c) :
    let del := lost++(o false).toList++(o true).toList
    Image ((Entries I loc room addr del).foldl (paint false) h) I room addr (I.eventSet \ EventIndex.removeTags I J p) := by
  let del := lost++(o false).toList++(o true).toList
  have lost_ (z) : z∈lost ↔ (z∈I.eventSet ∧ z.tag=.finite) ∧ ¬(z∈J.eventSet ∧ z.tag=.finite) := by
    rw [←List.mem_toFinset,gone,Finset.mem_sdiff];simp only [finiteTags,Finset.mem_filter]
  have list (z) : z∈del ↔ z∈lost ∨ z∈o false ∨ z∈o true := by simp [del]
  have finite (z) (mz : z∈del) : z∈I.eventSet ∧ z.tag=.finite := by
    rcases (list z).mp mz with m|m|m
    · exact ((lost_ z).mp m).1
    · have c := Finset.mem_filter.mp (Finset.mem_inter.mp ((kept false z).mp m)).1
      exact ⟨c.1,c.2.1⟩
    · have c := Finset.mem_filter.mp (Finset.mem_inter.mp ((kept true z).mp m)).1
      exact ⟨c.1,c.2.1⟩
  have live (e) (m : e∈Entries I loc room addr del) : Live h e := by
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    rcases (list z).mp mz with m|m|m
    · exact (st _ (List.mem_map_of_mem (f:=fun z => entry loc room (addr z) (RequestQueue.partner I z)) m)).live
    · obtain ⟨c,old⟩ := contacts false z m
      exact ⟨old.other.resident false,old.live⟩
    · obtain ⟨c,old⟩ := contacts true z m
      exact ⟨old.live,old.other.resident false⟩
  apply (retire_image ok gp ex inj old finite live).same_finite
  intro z fin
  have gone_ : z∈del ↔ z∈EventIndex.removeTags I J p := by
    rw [list,lost_,kept false z,kept true z,EventIndex.removeTags,Finset.mem_union,Finset.mem_sdiff,finite_incident fin]
    simp only [remaining,Finset.mem_inter,fin,and_true]
    have oldF (g) (m : z∈finiteIncident I p g) : z∈I.eventSet := (Finset.mem_filter.mp m).1
    tauto
  simp only [Finset.mem_sdiff,List.mem_toFinset,gone_]

theorem publish_scheduled {W I J p prior qs} (schedule : Scheduled W I J p prior qs)
    (s : Mem) (addr : Tagged→ℕ) (ok : J.Legal) (gp : GeneralPosition J.points) (ex : exclusive J)
    (inj : Set.InjOn (fun q => W.room q false) J.points)
    (partial_ : Image s.heap J W.room addr (J.eventSet \ requests I J p))
    (names : ∀q∈qs,q.id=addr q.tagged) (partners : ∀q∈qs,NativePartners.Linked s.heap W.loc J.left.toFinset J.right.toFinset false q.id q.tagged)
    (rooms : ∀q∈upperVertices J.points,Room s.heap W.loc W.room q)
    (links : Links s.heap 4 (FiniteQueue.ids qs) .nil) (nul : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (ptr : s.reg 36=nextAt (FiniteQueue.ids qs) .nil) :
    let rows := Entries J W.loc W.room addr (qs.map Ticket.tagged)
    ∃t,(program true 4).Runs s t (FiniteQueue.mark.cost+1+(((advance true 4).cost+2)*qs.length+1)) s.size ∧
      Image t.heap J W.room addr J.eventSet ∧ t.heap=rows.foldl (paint true) s.heap ∧
      ∀k : Reg,k∉[36,37,68,69] → t.reg k=s.reg k := by
  let zs := qs.map Ticket.tagged
  let rows := Entries J W.loc W.room addr zs
  have sub {z} (m : z∈requests I J p) : z∈J.eventSet := by
    rcases Finset.mem_union.mp m with born|same
    · exact (Finset.mem_sdiff.mp born).1
    · exact (Finset.mem_inter.mp (Finset.mem_filter.mp same).1).2
  have finite (z) (m : z∈zs) : z∈J.eventSet ∧ z.tag=.finite := by
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
    exact ⟨sub (schedule.issued q mq),rfl⟩
  have st (e) (m : e∈rows) : Stored s.heap e := by
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mz
    exact stored_of_linked ok gp ex (finite _ mz).1 (names q mq ▸ partners q mq) rooms
  have ids : rows.map Entry.event=FiniteQueue.ids qs := by
    simp only [rows,zs,Entries,FiniteQueue.ids,List.map_map]
    exact List.map_congr_left (fun q m => (names q m).symm)
  obtain ⟨t,run,heap,regs⟩ := EndpointIndex.run true 4 (by decide) (by decide) s rows st (ids ▸ links) nul zero (ids ▸ ptr)
  refine ⟨t,by simpa only [rows,zs,Entries,List.length_map] using run,heap ▸ ?_,heap,regs⟩
  apply (enroll_image ok gp ex inj partial_ finite (fun e m => (st e m).live)).same_finite
  intro z tag
  rw [Finset.mem_union,Finset.mem_sdiff,List.mem_toFinset]
  refine ⟨fun h => h.elim And.left (fun m => (finite z m).1),?_⟩
  intro seen
  by_cases fresh : z∈requests I J p
  · exact .inr (List.mem_map.mpr (schedule.complete z fresh tag))
  · exact .inl ⟨seen,fresh⟩

end DCH.Merger.Physical.BridgeCode.RepairBatch.EndpointIndex
