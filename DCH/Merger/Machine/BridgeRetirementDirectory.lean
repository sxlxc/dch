module

public import DCH.Merger.Machine.BridgeRayRetiredTags
public import DCH.Merger.Machine.BridgeFiniteEventLists

/-! Turn the local certificate difference and the reconciled ray directory
into the two old-partner lists consumed by inactive bridge births. Their
field-four links are written by the same bounded-space machine execution. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay RepairBatch CertificateDifference CertificateEventDelta
open scoped Classical

def retireDirectory : Code := .seq (assign (.clear 46)) (retiredSlots allRays)

theorem retire_directory (s : Mem) {I J : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points)
    (ex : exclusive I) (ok' : J.Legal) (gp' : GeneralPosition J.points) (ex' : exclusive J)
    (old now : Ray→Option RayRow) (earlier : Correct I old) (current : Correct J now)
    {extracted : Mem} {lost born labelSide}
    (delta : AddressedDelta I J extracted lost born labelSide)
    (head_ : s.reg 42=extracted.reg 42)
    (keptLinks : ∀j∈addresses lost,read s.heap j 4=read extracted.heap j 4)
    (dir : ℕ) (table : Table s.heap dir now) (port : s.reg 38=.ptr dir)
    (saved : Backup s old) (nil_ : s.reg 5=.nil)
    (loc : Point→ℕ) (eventAddr : Tagged→ℕ) (unique : Set.InjOn eventAddr I.eventSet)
    (finiteId : ∀u∈labelled (J.side labelSide).toFinset lost,u.1=eventAddr u.2)
    (rayId : ∀i,∀e∈old i,e.addr=eventAddr (directed i.2 e))
    (kept : ∀i,∀e∈now i,∀a∈choose e.point (old (false,i.2)) (old (true,i.2)),e=a)
    (fresh_ : ∀i,∀e∈now i,choose e.point (old (false,i.2)) (old (true,i.2))=none →
      ∀g,∀a∈old (g,i.2),e.addr≠a.addr)
    (partners : ∀u∈labelled (J.side labelSide).toFinset lost,NativePartners.Linked s.heap loc I.left.toFinset I.right.toFinset false u.1 u.2)
    (rays : ∀i,∀e∈old i,NativePartners.Linked s.heap loc I.left.toFinset I.right.toFinset i.2 e.addr (directed i.2 e)) :
    let queues := retiredLists J old (finiteBase (labelled (J.side labelSide).toFinset lost)) allRays
    ∃t,(retireDirectory.code 5).Runs s t 46 s.size ∧ t.heap.keys=s.heap.keys ∧
      Retarget.RetiredRows I J t.heap loc (queues false) (queues true) 4 ∧
      residentLists t queues ∧
      (∀j f,(∀i,∀e∈lostRay J old i,j≠e.addr) ∨ f≠4 → read t.heap j f=read s.heap j f) ∧
      ∀k : Reg,k∉[70,71,42,46] → t.reg k=s.reg k := by
  let finite_ := labelled (J.side labelSide).toFinset lost
  let base := finiteBase finite_
  let queues := retiredLists J old base allRays
  let v := s.put 46 .nil
  have oldTag (i : Ray) (e) (m : e∈old i) : directed i.2 e∈I.eventSet :=
    (issued_iff ok gp ex i.2 e).mpr ⟨i.1,(earlier i).symm.trans (by rw [show old i=some e from m];rfl)⟩
  have names (i j) (a) (ma : a∈old i) (b) (mb : b∈old j) (id_ : a.addr=b.addr) :
      directed i.2 a=directed j.2 b :=
    unique (oldTag i a ma) (oldTag j b mb) ((rayId i a ma).symm.trans (id_.trans (rayId j b mb)))
  have survives (i : Ray) (a : RayRow) (ma : a∈old i) : directed i.2 a∈J.eventSet ↔ ∃g, ∃e∈now (g,i.2),e.addr=a.addr := ray_survives earlier ok' gp' ex' current kept fresh_
    (fun j k a ma b mb id_ => congrArg Tagged.point (names j k a ma b mb id_)) i ma
  have separate (i j : Ray) (ne : i≠j) (e) (me : e∈lostRay J old i) (b) (mb : b∈lostRay J old j) (id_ : e.addr=b.addr) : False := by
    have a := (old_lost me).1
    have c := (old_lost mb).1
    have eq := names i j e a b c id_
    apply ne (ray_tag_unique earlier (z:=directed j.2 b) ?_ ?_)
    · rw [show old i=some e from a];simp [eq]
    · rw [show old j=some b from c];rfl
  have apart (i : Ray) (e) (me : e∈lostRay J old i) (g) (m : e.addr∈(base g).map Prod.fst) : False := by
    obtain ⟨u,mu,id_⟩ := List.mem_map.mp m
    have h := finiteBase_tag delta.lostLabels mu
    cases g with
    | true => simp [base,finiteBase] at mu
    | false =>
      have a := (old_lost me).1
      have eq := unique h.1 (oldTag i e a) ((finiteId u mu).symm.trans (id_.trans (rayId i e a)))
      exact ray_not_finite i.2 e ((congrArg Tagged.tag eq).symm.trans h.2.1)
  have alive (i) (e) (m : e∈lostRay J old i) : e.addr∈v.heap.keys := by
    obtain ⟨_,_,_,_,_,row,_⟩ := rays i e (old_lost m).1
    exact Finmap.mem_of_lookup_eq_some (fetch row).choose_spec.1
  have addrs : finite_.map Prod.fst=addresses lost := by simp [finite_,labelled,addresses,List.map_map,Function.comp_def]
  have heads : residentLists v base := by
    intro g;cases g
    · change s.reg 42=nextAt (finite_.map Prod.fst) .nil ∧ Links s.heap 4 (finite_.map Prod.fst) .nil
      rw [addrs];exact ⟨head_.trans delta.lostHead,delta.lostLinks.copy keptLinks⟩
    · exact ⟨rfl,trivial⟩
  have backupV : Backup v old := fun i => (Function.update_of_ne (by rcases i with ⟨g,b⟩;cases g <;> cases b <;> decide : backup i≠46) ..).trans (saved i)
  obtain ⟨t,exec,keys,ls,frame_,regs⟩ := retired_slots_exec allRays v dir J old now base table port backupV nil_ heads (by decide) survives alive separate apart
  have run : retireDirectory.exec s=some t := exec
  have tags := retired_tags ok gp ex earlier finite_ delta.lostLabels delta.lostOnce
  refine ⟨t,(Script.sound _ 5 run).1.mono (by decide) le_rfl,keys,⟨tags.1,tags.2,?_,(ls false).2,(ls true).2⟩,
    ls,fun j f safe => frame_ j f (safe.imp_left (fun h i _ => h i)),?_⟩
  · intro rev u mu
    have m : u∈queues rev := by cases rev <;> exact mu
    have oldpair : NativePartners.Linked s.heap loc I.left.toFinset I.right.toFinset rev u.1 u.2 := by
      rcases mem_retiredLists.mp m with m | ⟨i,_,direction,e,me,rfl⟩
      · cases rev with
        | true => simp [base,finiteBase] at m
        | false => exact partners u m
      · exact direction ▸ rays i e (old_lost me).1
    obtain ⟨a,b,edge,mixed,span,left,right⟩ := oldpair
    exact ⟨a,b,edge,mixed,span,(frame_ _ _ (.inr (by decide))).trans left,(frame_ _ _ (.inr (by decide))).trans right⟩
  · intro k safe;exact (regs k safe).trans (Function.update_of_ne (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe;exact safe.2.2.2 : k≠46) ..)

end DCH.Merger.Physical.BridgeCode.RayScan
