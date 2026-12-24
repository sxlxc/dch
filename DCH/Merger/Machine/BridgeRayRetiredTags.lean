module

public import DCH.Merger.Machine.BridgeRayRetiredLists

/-! The two lists contain each retired tag exactly once. This uses the
finite tag difference returned by the certificate phases and uniqueness
of the issuing slot for each ray. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RayScan
open PointerMachine FingerTree.Code SourceSplice Overlay RepairBatch
open CertificateDifference
open scoped Classical

def finiteBase (xs : List RetiredEntry) (dir : Bool) := if dir then [] else xs

theorem old_lost {J old i e} (mem : e∈lostRay J old i) :
    e∈old i ∧ directed i.2 e∉J.eventSet := by simpa [lostRay,Option.mem_def] using mem

theorem ray_not_finite (dir : Bool) (e : RayRow) : (directed dir e).tag≠.finite := by cases dir <;> exact fun h => EventTag.noConfusion h

theorem finiteBase_tag {I J : Inputs} {xs : List RetiredEntry}
    (tags : (xs.map Prod.snd).toFinset = finiteTags I \ finiteTags J) {g u} (m : u∈finiteBase xs g) :
    u.2∈I.eventSet ∧ u.2.tag=.finite ∧ u.2∉J.eventSet := by
  cases g with
  | true => simp [finiteBase] at m
  | false =>
    have a := Finset.mem_sdiff.mp (tags ▸ List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Prod.snd) m))
    obtain ⟨old,finite⟩ := Finset.mem_filter.mp a.1
    exact ⟨old,finite,fun hz => a.2 (Finset.mem_filter.mpr ⟨hz,finite⟩)⟩

private theorem originalSlot {I J old i j a b} (earlier : Correct I old)
    (ma : a∈lostRay J old i) (mb : b∈lostRay J old j) (eq : directed i.2 a=directed j.2 b) : i=j := by
  apply ray_tag_unique earlier (z:=directed j.2 b)
  · rw [show old i=some a from (old_lost ma).1];simp [eq]
  · rw [show old j=some b from (old_lost mb).1];rfl

theorem retired_tags {I J : Inputs} {old : Ray→Option RayRow} (ok : I.Legal)
    (gp : GeneralPosition I.points) (ex : exclusive I) (earlier : Correct I old)
    (xs : List RetiredEntry) (tags : (xs.map Prod.snd).toFinset=finiteTags I \ finiteTags J)
    (once : (xs.map Prod.snd).Nodup) :
    let lists := retiredLists J old (finiteBase xs) allRays
    ((lists false ++ lists true).map Prod.snd).toFinset=I.eventSet \ J.eventSet ∧
      ((lists false ++ lists true).map Prod.snd).Nodup := by
  let base := finiteBase xs
  let lists := retiredLists J old base allRays
  change ((lists false ++ lists true).map Prod.snd).toFinset=_ ∧ _
  have baseTag {g u} (m : u∈base g) := finiteBase_tag tags m
  have newTag {g u} (m : u∈lists g) : u.2∈I.eventSet ∧ u.2∉J.eventSet := by
    rcases mem_retiredLists.mp m with h|⟨i,_,_,e,me,rfl⟩
    · exact ⟨(baseTag h).1,(baseTag h).2.2⟩
    · obtain ⟨was,gone⟩ := old_lost me
      exact ⟨(issued_iff ok gp ex i.2 e).mpr ⟨i.1,(earlier i).symm.trans (by rw [show old i=some e from was];rfl)⟩,gone⟩
  constructor
  · ext z
    rw [List.mem_toFinset,List.mem_map,Finset.mem_sdiff]
    constructor
    · rintro ⟨u,m,rfl⟩
      exact (List.mem_append.mp m).elim newTag newTag
    · rintro ⟨was,gone⟩
      by_cases tag : z.tag=.finite
      · have lost : z∈finiteTags I \ finiteTags J := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨was,tag⟩,fun m => gone (Finset.mem_filter.mp m).1⟩
        obtain ⟨u,mu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (tags.symm ▸ lost))
        exact ⟨u,List.mem_append_left _ (mem_retiredLists.mpr (.inl (show u∈base false from mu))),rfl⟩
      · obtain ⟨i,mi,e,me,rfl⟩ := ray_rows_cover ok gp ex earlier was tag
        have lost : e∈lostRay J old i := by simp [lostRay,show old i=some e from me,gone]
        have g : entryOf i.2 e∈lists i.2 := mem_retiredLists.mpr (.inr ⟨i,mi,rfl,e,lost,rfl⟩)
        refine ⟨entryOf i.2 e,?_,rfl⟩
        cases d : i.2 <;> rw [d] at g
        · exact List.mem_append_left _ g
        · exact List.mem_append_right _ g
  · have one (is : List Ray) (nd : is.Nodup) (g : Bool) :
        ((retiredLists J old base is g).map Prod.snd).Nodup := by
      induction is with
      | nil => cases g <;> simp [retiredLists,base,finiteBase,once]
      | cons i is ih =>
        obtain ⟨fresh_,rest⟩ := List.nodup_cons.mp nd
        by_cases dir : g=i.2
        · cases h : lostRay J old i with
          | none => simpa [retiredLists,prependLost,dir,lostEntries,h] using (dir ▸ ih rest)
          | some e =>
            have tailOnce := ih rest
            subst g
            simp only [retiredLists,prependLost,ite_true,lostEntries,h,Option.map_some,Option.toList_some,List.singleton_append,List.map_cons,List.nodup_cons]
            refine ⟨?_,tailOnce⟩
            rintro hit
            obtain ⟨u,mu,eq⟩ := List.mem_map.mp hit
            rcases mem_retiredLists.mp mu with m|⟨j,mj,_,a,ma,rfl⟩
            · exact ray_not_finite i.2 e ((congrArg Tagged.tag eq).symm.trans (baseTag m).2.1)
            · exact fresh_ (originalSlot earlier ma h eq ▸ mj)
        · simpa [retiredLists,prependLost,dir] using ih rest
    rw [List.map_append,List.nodup_append]
    refine ⟨one _ (by decide) false,one _ (by decide) true,?_⟩
    rintro z hm w hw same
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp hm
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hw
    rcases mem_retiredLists.mp mv with m|⟨j,_,pol,b,mb,rfl⟩
    · simp [finiteBase] at m
    rcases mem_retiredLists.mp mu with m|⟨i,_,negative,a,ma,rfl⟩
    · exact ray_not_finite _ b ((congrArg Tagged.tag same).symm.trans (baseTag m).2.1)
    · have slots := originalSlot earlier ma mb same
      exact Bool.noConfusion (negative.trans ((congrArg Prod.snd slots).trans pol.symm))

end DCH.Merger.Physical.BridgeCode.RayScan
