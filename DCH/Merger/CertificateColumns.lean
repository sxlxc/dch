module

public import DCH.Merger.CertificateEventDelta

/-! A left-to-right scan of the bands already returns crossing columns in
order. At a common boundary the two adjacent bands may report the same
crossing. No sort or global event table is needed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.CertificateEventDelta
open Set Overlay
open scoped Classical

def columns {S T H} (bs : List (SiteBand S T H)) := (bs.flatMap SiteBand.handles).map (fun e => e.point.1)
def atColumn (S : Finset Point) (x : ℝ) := finiteTag (x,roof (UpperChain S) x)

private theorem handles_order {S T H} (b : SiteBand S T H) (width : b.lo<b.hi) :
    (b.handles.map (fun e => e.point.1)).Pairwise (·≤·) ∧ ∀ e∈b.handles, e.point.1∈Icc b.lo b.hi := by
  cases b with
  | ordinary b =>
    cases b with
    | normal a b =>
      cases a <;> cases b <;>
        simp_all [SiteBand.handles,Band.endpoints,SiteBand.lo,SiteBand.hi,Band.lo,Band.hi,SiteEnd.point,le_of_lt]
    | inverted a b =>
      simp_all [SiteBand.handles,Band.endpoints,SiteBand.lo,SiteBand.hi,Band.lo,Band.hi,le_of_lt]
  | reversed a b =>
    cases a <;> cases b <;>
      simp_all [SiteBand.handles,ReverseEnd.handles,SiteBand.lo,SiteBand.hi,ReverseEnd.column,le_of_lt]

theorem column_order {S T U H lo hi} {bs : List (SiteBand S T H)} (tile : SiteBand.Tiling U lo hi bs) :
    (columns bs).Pairwise (·≤·) ∧ ∀ x∈columns bs, x∈Icc lo hi := by
  induction tile with
  | nil => simp [columns]
  | @cons b r bs good width tail ih =>
    obtain ⟨sorted,range⟩ := handles_order b width
    have eq : columns (b::bs) = (b.handles.map (fun e => e.point.1)) ++ columns bs := by simp [columns]
    rw [eq]
    refine ⟨List.pairwise_append.mpr ⟨sorted,ih.1,?_⟩,?_⟩
    · intro x hx y hy
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      exact (range e he).2.trans (ih.2 _ hy).1
    · intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
        exact ⟨(range e he).1,(range e he).2.trans tail.span⟩
      · exact ⟨width.le.trans (ih.2 x hx).1,(ih.2 x hx).2⟩

/-- One finite tag per column, including both pieces of a shared boundary. -/
theorem columns_tags {S T U H lo hi} {bs : List (SiteBand S T H)} (tile : SiteBand.Tiling U lo hi bs) :
    bandTags lo hi bs = ((columns bs).map (atColumn S)).toFinset := by
  classical
  ext z
  simp only [bandTags,columns,List.mem_toFinset,List.mem_filter,List.mem_map,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨e,m,rfl⟩,_⟩
    exact ⟨e.point.1,⟨e,m,rfl⟩,congrArg finiteTag (Prod.ext rfl e.height.symm)⟩
  · rintro ⟨_,⟨e,m,rfl⟩,rfl⟩
    exact ⟨⟨e,m,congrArg finiteTag (Prod.ext rfl e.height)⟩,(column_order tile).2 _ (List.mem_map_of_mem (f:=fun f => f.point.1) m)⟩

end DCH.Merger.CertificateEventDelta
