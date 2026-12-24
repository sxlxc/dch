module

public import DCH.Merger.Machine.BridgeIndexPhases

/-! Identify the membership functions returned by the two native event
phases with the exact partner buckets of the new merger. Event rows and
visible locators may change in the repaired region. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.EventIndex
open PointerMachine FingerTree.Code SourceSplice Overlay EventLinks
open scoped Classical

def geometryRows (I : Inputs) (loc : Point → ℕ) (addr : Tagged → ℕ) (a : ℕ) :=
  (I.eventSet.filter (fun z => loc (RequestQueue.partner I z).2 = a)).image addr

theorem geometry_mem {I loc addr a i} :
    i ∈ geometryRows I loc addr a ↔ ∃ z ∈ I.eventSet, loc (RequestQueue.partner I z).2=a ∧ addr z=i := by
  simp [geometryRows,and_assoc]

theorem deleted_mem (cs : List (ℕ × ℕ)) (rows : ℕ → Finset ℕ) (a i : ℕ) :
    i ∈ deleted rows cs a ↔ i ∈ rows a ∧ (i,a) ∉ cs := by
  induction cs generalizing rows with
  | nil => simp [deleted]
  | cons q cs ih =>
    rw [show deleted rows (q :: cs) = deleted (Function.update rows q.2 ((rows q.2).erase q.1)) cs from rfl,ih]
    rcases q with ⟨j,b⟩
    by_cases eq : a=b <;> by_cases same : i=j <;> simp [eq,same,Function.update_of_ne,and_comm]

private theorem inserted_mem (cs : List (ℕ × Tagged)) (rows : ℕ → Finset ℕ) (dest : Tagged → ℕ) (a i : ℕ) :
    i ∈ inserted rows dest cs a ↔ i ∈ rows a ∨ ∃ z, (i,z) ∈ cs ∧ dest z=a := by
  induction cs generalizing rows with
  | nil => simp [inserted]
  | cons q cs ih =>
    rw [show inserted rows dest (q :: cs) = inserted (Function.update rows (dest q.2) (insert q.1 (rows (dest q.2)))) dest cs from rfl,ih]
    rcases q with ⟨j,z⟩
    by_cases eq : dest z=a <;> by_cases same : i=j <;> simp_all [Function.update_of_ne,eq_comm,or_and_right,exists_or]

/-- Physical row identity for the list emitted by a repair phase. -/
def Names (rows : List (ℕ × Tagged)) (addr : Tagged → ℕ) (tags : Finset Tagged) :=
  ∀ i z, (i,z) ∈ rows ↔ addr z=i ∧ z ∈ tags

/-- For complete delta lists, the two physical phases restore *every*
right-endpoint bucket. A surviving event off the deleted vertex keeps its
original row and surviving right-hand locator. No unchanged partner has
to be provided to either loop. -/
theorem replacement_buckets {I : Inputs} {d p L} (ok : I.Legal) (edit : LegalReplace I d p L)
    (oldGP : GeneralPosition I.points) (gp : GeneralPosition (I.replace d p L).points)
    (ex : exclusive I) (ex' : exclusive (I.replace d p L))
    (oldLoc newLoc : Point → ℕ) (oldAddr newAddr : Tagged → ℕ) (del add : List (ℕ × Tagged))
    (unique : Set.InjOn oldAddr I.eventSet)
    (retired : Names del oldAddr (removeTags I (I.replace d p L) p))
    (enrolled : Names add newAddr (requests I (I.replace d p L) p))
    (stable : ∀ z ∈ I.eventSet \ removeTags I (I.replace d p L) p, newAddr z=oldAddr z)
    (locators : ∀ x ∈ I.visible, x ≠ p → newLoc x=oldLoc x) :
    let J := I.replace d p L
    let before := fun z => oldLoc (RequestQueue.partner I z).2
    let after_ := fun z => newLoc (RequestQueue.partner J z).2
    inserted (deleted (geometryRows I oldLoc oldAddr) (memberAddresses before del)) after_ add =
      geometryRows J newLoc newAddr := by
  let J := I.replace d p L
  let gone := removeTags I J p
  let fresh := requests I J p
  let before := fun z => oldLoc (RequestQueue.partner I z).2
  let after_ := fun z => newLoc (RequestQueue.partner J z).2
  have oldSub : gone ⊆ I.eventSet := Finset.union_subset Finset.sdiff_subset (Finset.filter_subset ..)
  have newSub : fresh ⊆ J.eventSet := by
    rw [show fresh = (J.eventSet \ I.eventSet) ∪ (incident I p \ (I.eventSet \ J.eventSet)) from requests_incident ..]
    intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · exact (Finset.mem_sdiff.mp h).1
    · by_contra miss
      exact (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1,miss⟩)
  have same := (replacement_delta ok edit oldGP gp ex ex').2.2
  have linked {z} (hz : z ∈ I.eventSet \ gone) : after_ z = before z := by
    have was := (Finset.mem_sdiff.mp hz).1
    have edge := RequestQueue.partner_spec ok oldGP ex was
    have ne : (RequestQueue.partner I z).2 ≠ p := fun e => (Finset.mem_sdiff.mp hz).2
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨was,_,edge,.inr e⟩))
    change newLoc (RequestQueue.partner J z).2 = oldLoc (RequestQueue.partner I z).2
    rw [←same z hz]
    exact locators _ (mem_upperChain.mpr edge.1.2.1) ne
  funext a
  ext i
  change i ∈ inserted (deleted (geometryRows I oldLoc oldAddr) (memberAddresses before del)) after_ add a ↔ _
  rw [inserted_mem,deleted_mem,geometry_mem,geometry_mem]
  constructor
  · rintro (⟨⟨z,was,owner,id⟩,kept⟩ | ⟨z,m,owner⟩)
    · have hz : z ∈ I.eventSet \ gone := Finset.mem_sdiff.mpr ⟨was,fun lost => by
        apply kept
        exact List.mem_map.mpr ⟨(i,z),(retired i z).mpr ⟨id,lost⟩,Prod.ext rfl owner⟩⟩
      exact ⟨z,(Finset.mem_sdiff.mp (untouched_sets I J p ▸ hz)).1,(linked hz).trans owner,(stable z hz).trans id⟩
    · obtain ⟨id,f⟩ := (enrolled i z).mp m
      exact ⟨z,newSub f,owner,id⟩
  · rintro ⟨z,now,owner,id⟩
    by_cases f : z ∈ fresh
    · exact .inr ⟨z,(enrolled i z).mpr ⟨id,f⟩,owner⟩
    have hz : z ∈ I.eventSet \ gone := (untouched_sets I J p).symm ▸ Finset.mem_sdiff.mpr ⟨now,f⟩
    have old := (Finset.mem_sdiff.mp hz).1
    have original := (stable z hz).symm.trans id
    refine .inl ⟨⟨z,old,(linked hz).symm.trans owner,original⟩,?_⟩
    rintro deleted_
    obtain ⟨⟨j,y⟩,m,eq⟩ := List.mem_map.mp deleted_
    obtain ⟨atRow,lost⟩ := (retired j y).mp m
    have val : j=i := congrArg Prod.fst eq
    have sameTag := unique old (oldSub lost) (original.trans (atRow.trans val).symm)
    exact (Finset.mem_sdiff.mp hz).2 (sameTag ▸ lost)

end DCH.Merger.Physical.BridgeCode.EventIndex
