module

public import DCH.Merger.Machine.LostEqualityCompareSites
public import DCH.Merger.Machine.LostEqualityProjectList

/-! Relate the addresses returned by the difference walk to the original
public rows, including uniqueness and separation of the two outputs. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode
open CertificateDifference (Ordered changed changed_columns)
open scoped Classical

structure SelectedRows (xs ys ds : List ComparisonRow) : Prop where
  keys : ds.map ComparisonRow.key=changed (xs.map ComparisonRow.key) (ys.map ComparisonRow.key)
  sub : ds.Sublist xs.reverse

theorem select_rows (xs ys : List ComparisonRow) : ∃ds,SelectedRows xs ys ds := by
  let x := xs.map ComparisonRow.key
  let y := ys.map ComparisonRow.key
  have sub := (CertificateDifference.sublist_minus (CertificateDifference.uniqueRows x) y).trans
    (CertificateDifference.unique_sublist x)
  have rev : (changed x y).Sublist (xs.reverse.map ComparisonRow.key) := by
    simpa only [CertificateDifference.changed,List.map_reverse,x] using sub.reverse
  obtain ⟨ds,part,eq⟩ := List.sublist_map_iff.mp rev
  exact ⟨ds,eq.symm,part⟩

theorem SelectedRows.subset {xs ys ds} (q : SelectedRows xs ys ds) : ∀r∈ds,r∈xs :=
  fun _ h => List.mem_reverse.mp (q.sub.subset h)

theorem SelectedRows.refs {xs ys ds} (q : SelectedRows xs ys ds) {h : Storage} (r : ComparisonRows h xs) :
    References h ds := fun v m => r.references v (q.subset v m)

theorem SelectedRows.scratch {xs ys ds} (q : SelectedRows xs ys ds) :
    scratchIds ds=CertificateDifference.addresses (changed (xs.map ComparisonRow.key) (ys.map ComparisonRow.key)) := by
  rw [←q.keys];simp [scratchIds,CertificateDifference.addresses,ComparisonRow.key,List.map_map,Function.comp_def]

theorem SelectedRows.columns {xs ys ds} (q : SelectedRows xs ys ds) (ox : Ordered (xs.map ComparisonRow.key))
    (oy : Ordered (ys.map ComparisonRow.key)) :
    (ds.map ComparisonRow.column).Nodup ∧
    ∀k,k∈ds.map ComparisonRow.column ↔ k∈xs.map ComparisonRow.column ∧ k∉ys.map ComparisonRow.column := by
  obtain ⟨unique,exact_⟩ := changed_columns _ _ ox oy
  rw [←q.keys] at unique exact_
  have eq (l : List ComparisonRow) : ((l.map ComparisonRow.key).map Prod.snd)=(l.map ComparisonRow.column).map Neg.neg := by
    simp [List.map_map,ComparisonRow.key,Function.comp_def]
  simp only [eq] at unique exact_
  have neg (k : ℝ) (l : List ComparisonRow) : -k∈(l.map ComparisonRow.column).map Neg.neg ↔ k∈l.map ComparisonRow.column := by
    simp only [List.mem_map,neg_inj]
    constructor
    · rintro ⟨x,mem,e⟩; exact e ▸ mem
    · exact fun m => ⟨_,m,rfl⟩
  exact ⟨(List.nodup_map_iff neg_injective).mp unique,fun k => by simpa only [neg] using exact_ (-k)⟩

theorem SelectedRows.unique {xs ys ds} (q : SelectedRows xs ys ds) (ox : Ordered (xs.map ComparisonRow.key))
    (oy : Ordered (ys.map ComparisonRow.key)) {h : Storage} (rows : ComparisonRows h xs) : (publicIds ds).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp (q.columns ox oy).1)
  intro a b am bm different same
  exact different ((q.refs rows a am).2.unique (q.refs rows b bm).2 same)

theorem SelectedRows.disjoint {xs ys as_ bs} (a : SelectedRows xs ys as_) (b : SelectedRows ys xs bs)
    (ox : Ordered (xs.map ComparisonRow.key)) (oy : Ordered (ys.map ComparisonRow.key)) {h : Storage}
    (first : ComparisonRows h xs) (last : ComparisonRows h ys) (i) (m : i∈publicIds as_) : i∉publicIds bs := by
  obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
  rintro hit
  obtain ⟨q,mq,eq⟩ := List.mem_map.mp hit
  have agree : q.column=p.column := (b.refs last q mq).2.unique (a.refs first p mp).2 eq
  exact ((a.columns ox oy).2 p.column |>.mp (List.mem_map_of_mem (f:=ComparisonRow.column) mp)).2
    (agree ▸ List.mem_map_of_mem (f:=ComparisonRow.column) (b.subset q mq))

end DCH.Merger.Physical.PaperReplace.EqualityIndex
