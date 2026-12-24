module

public import DCH.Merger.Machine.BridgeIndexHarvest

/-! The certificate merge retires precisely its lost event rows. Parking
the two incident buckets afterwards supplies precisely the surviving
old requests, disjoint from the freshly produced request rows. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.CertificateDifference
open PointerMachine FingerTree.Code SourceSplice Overlay CertificateEventDelta EventIndex
open scoped Classical

private theorem residual {I : Inputs} {loc : Point→ℕ} {addr : Tagged→ℕ} {lost : Finset Tagged}
    (sub : lost⊆I.eventSet) (inj : Set.InjOn addr I.eventSet) (rows : List (ℕ×Tagged)) (names : Names rows addr lost) :
    let dest := fun z => loc (RequestQueue.partner I z).2
    ∀ a, deleted (geometryRows I loc addr) (memberAddresses dest rows) a = geometryRows I loc addr a \ lost.image addr := by
  intro dest a
  ext i
  rw [deleted_mem,Finset.mem_sdiff]
  apply and_congr_right
  intro member
  obtain ⟨z,old,owner,atRow⟩ := geometry_mem.mp member
  apply not_congr
  constructor
  · rintro m
    obtain ⟨q,h,eq⟩ := List.mem_map.mp m
    obtain ⟨id,gone⟩ := (names q.1 q.2).mp h
    exact Finset.mem_image.mpr ⟨q.2,gone,id.trans (congrArg Prod.fst eq)⟩
  · rintro m
    obtain ⟨y,gone,id⟩ := Finset.mem_image.mp m
    have equal := inj (sub gone) old (id.trans atRow.symm)
    subst y
    exact List.mem_map.mpr ⟨(i,z),(names i z).mpr ⟨atRow,gone⟩,Prod.ext rfl owner⟩

private theorem subtract_incident {I : Inputs} {p : Point} {lost : Finset Tagged} (sub : lost⊆I.eventSet)
    (addr : Tagged→ℕ) (inj : Set.InjOn addr I.eventSet) :
    (incident I p).image addr \ lost.image addr = (incident I p \ lost).image addr := by
  ext i
  constructor
  · rintro inSet
    obtain ⟨inc,no⟩ := Finset.mem_sdiff.mp inSet
    obtain ⟨z,mark,rfl⟩ := Finset.mem_image.mp inc
    exact Finset.mem_image.mpr ⟨z,Finset.mem_sdiff.mpr ⟨mark,fun h => no (Finset.mem_image_of_mem _ h)⟩,rfl⟩
  · rintro m
    obtain ⟨z,mark,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨inc,no⟩ := Finset.mem_sdiff.mp mark
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ inc,?_⟩
    rintro bad
    obtain ⟨y,lost,eq⟩ := Finset.mem_image.mp bad
    exact no (inj (sub lost) (Finset.mem_filter.mp inc).1 eq ▸ lost)

def harvest : Routine R 10 := .seq 5 retireChanges (parkBoth.code 5)

/-- Starting at the two resident boundary streams, recover every scheduled
request. Register 20 heads the newly inserted events, and registers 40
and 41 head just the surviving incident events. Their geometric tag sets
are disjoint even when the pivot lost several equalities. -/
theorem requests_run {I J : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    {s t : Mem} {S xs ys} (queues : Queues s t S xs ys (I.eventSet \ J.eventSet) (J.eventSet \ I.eventSet))
    (ox : Ordered xs) (oy : Ordered ys) (nd : (addresses xs).Nodup)
    (loc : Point→ℕ) (locInj : Set.InjOn loc (upperVertices I.points))
    (addr : Tagged→ℕ) (addrInj : Set.InjOn addr I.eventSet)
    (located : ∀ x∈uniqueRows xs, addr (atColumn S x.2)=x.1)
    (port : ∀ z∈I.eventSet, z.tag=.finite → read s.heap (addr z) (rightField false)=some (.ptr (loc (RequestQueue.partner I z).2)))
    {idx} (rep : Represents s.heap idx (visibleHandles I loc) (geometryRows I loc addr))
    {pre post : List Point} {p : Point} (cut : I.visible=pre++p::post)
    (pivot : s.reg 0=.ptr (loc p)) (right : s.reg 3=Publish.encode loc post.head?) (null : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    let lost := I.eventSet \ J.eventSet
    let stored := fun a => geometryRows I loc addr a \ lost.image addr
    let successor := post.head?.map loc
    ∃ (u : WideMem) (ix : Index) (us vs : List ℕ), harvest.Runs (wide s idx) u (90*(xs.length+ys.length)+37*lost.card+39) s.size ∧
      u.heap=place t.heap ix ∧ Represents t.heap ix (visibleHandles I loc) (restRows stored (loc p) successor) ∧
      u.reg 40=nextAt us .nil ∧ u.reg 41=nextAt vs .nil ∧ Follows ix us ∧ Follows ix vs ∧ (us++vs).Nodup ∧
      (us++vs).toFinset = (incident I p \ lost).image addr ∧ us.length+vs.length≤6 ∧
      u.reg 20=nextAt (addresses (changed ys xs)) .nil ∧ Links t.heap 4 (addresses (changed ys xs)) .nil ∧
      ((labelled S (changed ys xs)).map Prod.snd).toFinset ∪ (incident I p \ lost) = requests I J p ∧
      Disjoint ((labelled S (changed ys xs)).map Prod.snd).toFinset (incident I p \ lost) := by
  let lost := I.eventSet \ J.eventSet
  let a := loc p
  let b := post.head?.map loc
  let dest := fun z => loc (RequestQueue.partner I z).2
  let erased := labelled S (changed xs ys)
  have names : Names erased addr lost := by
    change Names (labelled S (changed xs ys)) addr (I.eventSet \ J.eventSet)
    rw [←queues.lostLabels]
    exact queue_names S xs ys ox oy addr located
  have res := residual (loc:=loc) (lost:=lost) Finset.sdiff_subset addrInj erased names
  have old (x) (m : x∈changed xs ys) : dest (atColumn S x.2)∈visibleHandles I loc ∧ x.1∈geometryRows I loc addr (dest (atColumn S x.2)) ∧
      read s.heap x.1 (rightField false)=some (.ptr (dest (atColumn S x.2))) := by
    have row : (x.1,atColumn S x.2)∈erased := List.mem_map_of_mem (f:=fun q => (q.1,atColumn S q.2)) m
    obtain ⟨same,gone⟩ := (names x.1 _).mp row
    have genuine := (Finset.mem_sdiff.mp gone).1
    have end_ := (RequestQueue.partner_spec ok gp ex genuine).1.2.1
    exact ⟨List.mem_toFinset.mpr (List.mem_map_of_mem (mem_upperChain.mpr end_)),geometry_mem.mpr ⟨_,genuine,rfl,same⟩,
      same ▸ port _ genuine rfl⟩
  obtain ⟨v,iv,run,heap,valid,newHead,newLink,nul,_,pos,succ⟩ := retire_changes queues nd null zero rep
    (fun h m => capacity_after ok gp ex locInj addr m) dest old
  obtain ⟨ma,mb⟩ := pivot_ports cut loc locInj
  have rhs : v.reg 3=(b.map Word.ptr).getD .nil := by rw [succ,right]; cases e : post.head? <;> simp [Publish.encode,b,e]
  obtain ⟨u,us,vs,park,final,valid',atU,atV,links,links',nodup,bothSets,reg⟩ := park_lists valid ma mb v heap (pos.trans pivot) rhs nul
  let g := geometryRows I loc addr
  have combined : (us++vs).toFinset=(incident I p \ lost).image addr := by
    rw [bothSets]
    have buckets := incident_buckets ok gp ex loc locInj addr cut
    rw [←subtract_incident Finset.sdiff_subset addr addrInj,←buckets]
    cases post.head? with
    | none => simpa using res (loc p)
    | some q => simpa [Finset.union_sdiff_distrib] using congrArg₂ (·∪·) (res (loc p)) (res (loc q))
  have size : v.size=s.size := by simp [Store.size,heap,place,queues.keys]
  have cap := (Finset.card_image_le (f:=addr) (s:=incident I p \ lost)).trans
    ((Finset.card_le_card Finset.sdiff_subset).trans (incident_card ok gp ex p))
  rw [←combined,List.toFinset_card_of_nodup nodup,List.length_append] at cap
  refine ⟨u,_,us,vs,(Routine.seq_runs 5 run park).mono (by omega) (by simp [size]),final,?_,atU,atV,links,links',nodup,combined,cap,
    reg.trans newHead,newLink,?_,?_⟩
  · exact (show deleted g (memberAddresses dest erased) = (fun i => g i \ lost.image addr) from funext res) ▸ valid'
  · rw [queues.freshLabels,requests_incident]
  · rw [queues.freshLabels]
    exact Finset.disjoint_left.mpr (fun z h m => (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp m).1).1)

end DCH.Merger.Physical.BridgeCode.CertificateDifference
