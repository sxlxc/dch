module

public import DCH.Merger.Machine.LostEqualityChangedRows
public import DCH.Merger.ReestablishPatchCrossings

/-! Interpret the public ids and positive columns of an occurrence stream
on the stationary roof. The subtraction of columns also subtracts points. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open Historical Overlay GuardIndex BridgeCode CertificateEventDelta
open CertificateDifference (Ordered labelled)
open scoped Classical

def rowTags (S : Finset Point) (xs : List ComparisonRow) := (xs.map ComparisonRow.column).map (atColumn S)

theorem public_tags (S : Finset Point) (xs : List ComparisonRow) :
    (labelled S (xs.map ComparisonRow.source)).map Prod.snd=rowTags S xs := by
  simp [rowTags,CertificateDifference.labelled_keys,List.map_map,ComparisonRow.source,Function.comp_def]

theorem SelectedRows.labels {xs ys ds} (q : SelectedRows xs ys ds) (S : Finset Point)
    (ox : Ordered (xs.map ComparisonRow.key)) (oy : Ordered (ys.map ComparisonRow.key)) :
    (rowTags S ds).Nodup ∧ (rowTags S ds).toFinset=(rowTags S xs).toFinset\(rowTags S ys).toFinset := by
  obtain ⟨nd,member⟩ := q.columns ox oy
  have inject : Function.Injective (atColumn S) := fun _ _ eq => congrArg (fun z : Tagged => z.point.1) eq
  refine ⟨nd.map inject,?_⟩
  ext z
  simp only [rowTags,List.mem_toFinset,Finset.mem_sdiff,List.mem_map,exists_exists_and_eq_and]
  constructor
  · rintro ⟨r,m,eq⟩
    obtain ⟨present,absent⟩ := (member r.column).mp (List.mem_map_of_mem (f:=ComparisonRow.column) m)
    obtain ⟨v,mem,same⟩ := List.mem_map.mp present
    exact ⟨⟨v,mem,(congrArg (atColumn S) same).trans eq⟩,fun ⟨w,mw,e⟩ => absent (List.mem_map.mpr ⟨w,mw,inject (e.trans eq.symm)⟩)⟩
  · rintro ⟨⟨r,m,eq⟩,miss⟩
    have inside : r.column∈ds.map ComparisonRow.column := (member _).mpr ⟨List.mem_map_of_mem (f:=ComparisonRow.column) m,by
      rintro hit
      obtain ⟨y,my,same⟩ := List.mem_map.mp hit
      exact miss ⟨y,my,(congrArg (atColumn S) same).trans eq⟩⟩
    obtain ⟨v,mv,same⟩ := List.mem_map.mp inside
    exact ⟨v,mv,(congrArg (atColumn S) same).trans eq⟩

theorem site_values {S T G} {table : CandidateTable S} {a b : SiteEnd S T G} (ss : Sites table a b)
    (ends : Point→EndRow) (columns : ∀p,(ends p).column=p.1) :
    ((ss.records.map ownerKey).filterMap (eventValue ends))=ss.rightCrossings.map (fun p => ((ends p).addr,p.1)) := by
  change _=(ss.records.filterMap (fun v => crossingOf (ownerKey v))).map _
  induction ss.records with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,List.filterMap_cons]
    cases e : crossingOf (ownerKey v) <;> simp only [eventValue,e,Option.map_none,Option.map_some,List.map_cons,columns,ih]

theorem values_tags {S T G} {table : CandidateTable S} {a b : SiteEnd S T G} (ss : Sites table a b)
    (ends : Point→EndRow) (columns : ∀p,(ends p).column=p.1) (xs : List ComparisonRow)
    (values : xs.map ComparisonRow.source=((ss.records.map ownerKey).filterMap (eventValue ends)).reverse) :
    (rowTags S xs).toFinset=(ss.rightCrossings.map finiteTag).toFinset ∧
    ∀r∈xs,r.publicId=(ends (atColumn S r.column).point).addr := by
  rw [site_values ss ends columns] at values
  have roof (p) (m : p∈ss.rightCrossings) : atColumn S p.1=finiteTag p := by
    obtain ⟨v,_,h⟩ := List.mem_filterMap.mp m
    cases v with
    | selected c => simp [ownerKey,crossingOf] at h
    | equality e =>
      obtain rfl : e.point=p := by simpa [ownerKey,crossingOf] using h
      exact congrArg finiteTag (Prod.ext rfl e.height.symm)
  have members (r : ComparisonRow) (m : r∈xs) :
      ∃p∈ss.rightCrossings,(ends p).addr=r.publicId ∧ p.1=r.column := by
    have occurs := List.mem_reverse.mp (values ▸ List.mem_map_of_mem (f:=ComparisonRow.source) m)
    obtain ⟨p,mem,eq⟩ := List.mem_map.mp occurs
    exact ⟨p,mem,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  constructor
  · ext z
    simp only [rowTags,List.mem_toFinset,List.mem_map,exists_exists_and_eq_and]
    constructor
    · rintro ⟨r,mem,rfl⟩
      obtain ⟨p,mp,_,same⟩ := members r mem
      exact ⟨p,mp,same ▸ (roof p mp).symm⟩
    · rintro ⟨p,mp,rfl⟩
      have occurs : ((ends p).addr,p.1)∈xs.map ComparisonRow.source := by
        rw [values,List.mem_reverse];exact List.mem_map_of_mem (f:=fun p : Point => ((ends p).addr,p.1)) mp
      obtain ⟨r,m,eq⟩ := List.mem_map.mp occurs
      exact ⟨r,m,(congrArg (atColumn S) (congrArg Prod.snd eq)).trans (roof p mp)⟩
  · intro r m
    obtain ⟨p,mp,id,same⟩ := members r m
    rw [←same,roof p mp]
    exact id.symm

end DCH.Merger.Physical.PaperReplace.EqualityIndex
