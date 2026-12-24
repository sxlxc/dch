module

public import DCH.Merger.GuardedRenewal
public import DCH.Merger.TaggedDamage

/-! Obtain the finite-event delta directly from the boundary handles of an
old certificate and its Phase I output. In an interior slab both sources
span every column, so every boundary equality there is transverse. The
edited source graph is unchanged beyond its true neighbor columns. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.CertificateEventDelta
open Set Overlay Historical
open scoped Classical

def finiteTag (p : Point) : Tagged := ⟨p,.finite⟩

/-- The projection scans precisely the handles stored on the returned
bands. Restrict to the closed slab to account for the exterior guards. -/
def bandTags {S T : Finset Point} {H : Finset Shortcut} (lo hi : ℝ) (bs : List (SiteBand S T H)) :=
  (((bs.flatMap SiteBand.handles).map (fun e => finiteTag e.point)).filter (fun z => decide (z.point.1 ∈ Icc lo hi))).toFinset

private theorem band_mem {S T H lo hi} {bs : List (SiteBand S T H)} {z : Tagged} :
    z ∈ bandTags lo hi bs ↔ z.tag=.finite ∧ z.point.1 ∈ Icc lo hi ∧ ∃ e ∈ bs.flatMap SiteBand.handles, e.point=z.point := by
  simp only [bandTags,List.mem_toFinset,List.mem_filter,List.mem_map,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨e,m,rfl⟩,col⟩
    exact ⟨rfl,col,e,m,rfl⟩
  · rintro ⟨kind,col,e,m,eq⟩
    exact ⟨⟨e,m,by cases z; simp_all [finiteTag]⟩,col⟩

private theorem graph_interior {S : Finset Point} {p : Point} (inner : InnerSpan (UpperChain S) p.1) :
    p ∈ upperHull S ↔ Graph (edges (UpperChain S)) p :=
  (upperHull_iff_graph_or_ray p).trans (or_iff_left (fun ray => ray.2.1 inner))

theorem finite_member {I : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points)
    (dis : Disjoint I.left.toFinset I.right.toFinset) (dir : Bool) {z : Tagged} (finite : z.tag=.finite) :
    z ∈ I.eventSet ↔ Graph (edges (UpperChain (I.side (!dir)).toFinset)) z.point ∧
      Graph (edges (UpperChain (I.side dir).toFinset)) z.point := by
  rw [(eventSet_spec ok gp dis).1]
  have equiv : z.Genuine I.left.toFinset I.right.toFinset ↔
      Graph (edges (UpperChain I.left.toFinset)) z.point ∧ Graph (edges (UpperChain I.right.toFinset)) z.point := by
    constructor
    · rintro (⟨_,f,b⟩|⟨k,ray,_⟩)
      · exact ⟨f,b⟩
      · cases k <;> simp [finite] at ray
    · exact fun h => .inl ⟨finite,h⟩
  cases dir <;> simpa only [Inputs.side,Bool.not_false,Bool.not_true,ite_true,ite_false,Bool.false_eq_true,and_comm] using equiv

theorem band_finite {S V U : Finset Point} {H : Finset Shortcut} {lo hi : ℝ} {bs : List (SiteBand S V H)}
    (tiling : SiteBand.Tiling U lo hi bs) (model : RoofSite S V U H lo hi) (width : lo<hi)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure V)) (gp : GeneralPosition (S∪V : Finset Point))
    (dis : Disjoint S V) (domains : ∀ x ∈ Icc lo hi, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain V) x)
    (z : Tagged) : z ∈ bandTags lo hi bs ↔ z.tag=.finite ∧ z.point.1 ∈ Icc lo hi ∧
      Graph (edges (UpperChain S)) z.point ∧ Graph (edges (UpperChain V)) z.point := by
  rw [band_mem]
  constructor
  · rintro ⟨tag,col,mem⟩
    obtain ⟨l,r⟩ := (tiling.exact_equalities model width cuts gp dis domains col).mp mem
    exact ⟨tag,col,(graph_interior (domains _ col).1).mp l,(graph_interior (domains _ col).2).mp r⟩
  · rintro ⟨tag,col,l,r⟩
    exact ⟨tag,col,(tiling.exact_equalities model width cuts gp dis domains col).mpr
      ⟨(graph_interior (domains _ col).1).mpr l,(graph_interior (domains _ col).2).mpr r⟩⟩

private theorem side_member {I : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points)
    (dis : Disjoint I.left.toFinset I.right.toFinset) {z : Tagged} (ray : z.tag ≠ .finite) :
    z ∈ I.eventSet ↔ z ∈ I.sideSet := by
  refine ⟨fun h => (eventSet_spec ok gp dis).2 z h ray,?_⟩
  intro hz
  apply ((eventSet_spec ok gp dis).1 z).mpr
  right
  have side := sideEvents_spec.mp (List.mem_toFinset.mp hz)
  simpa only [←ok.1,←ok.2] using side

private theorem ray_only {I : Inputs} {z : Tagged} (m : z ∈ I.sideSet) : z.tag ≠ .finite := by
  obtain ⟨d,tag,_⟩ := sideEvents_spec.mp (List.mem_toFinset.mp m)
  cases d <;> simp [tag]

/-- One direction of the complete event delta. In the ordinary interior
all finite candidates come from the two local endpoint lists. The only
other candidates are the at most four directed end events in each state. -/
private theorem difference {I J : Inputs} (oi : I.Legal) (oj : J.Legal)
    (gi : GeneralPosition I.points) (gj : GeneralPosition J.points)
    (di : Disjoint I.left.toFinset I.right.toFinset) (dj : Disjoint J.left.toFinset J.right.toFinset)
    {old new_ : Finset Tagged} {lo hi : ℝ}
    (oldLocal : ∀ z, z ∈ old ↔ z.tag=.finite ∧ z.point.1∈Icc lo hi ∧ z ∈ I.eventSet)
    (newLocal : ∀ z, z ∈ new_ ↔ z.tag=.finite ∧ z.point.1∈Icc lo hi ∧ z ∈ J.eventSet)
    (outside : ∀ z : Tagged, z.tag=.finite → z.point.1 ∉ Icc lo hi → (z ∈ I.eventSet ↔ z ∈ J.eventSet)) :
    (old \ new_) ∪ (I.sideSet \ J.sideSet) = I.eventSet \ J.eventSet := by
  ext z
  by_cases finite : z.tag=.finite
  · have a : z ∉ I.sideSet := fun h => ray_only h finite
    by_cases col : z.point.1∈Icc lo hi
    · simp [oldLocal z,newLocal z,finite,a,col]
    · simp [oldLocal z,newLocal z,a,col,outside z finite col]
  · simp only [Finset.mem_union,Finset.mem_sdiff,oldLocal z,finite,false_and,false_or,
      side_member oi gi di finite,side_member oj gj dj finite]

/-- The changed tags for an interior splice, computed from the old
archive and Phase I's actual tiling, together with the two end-event
lists. No global crossing list is used to form either delta. -/
theorem from_tilings {I J : Inputs} (dir : Bool) (oi : I.Legal) (oj : J.Legal)
    (gi : GeneralPosition I.points) (gj : GeneralPosition J.points)
    (di : Disjoint I.left.toFinset I.right.toFinset) (dj : Disjoint J.left.toFinset J.right.toFinset)
    {S V T U W : Finset Point} (sameOld : (I.side (!dir)).toFinset=S) (sameNew : (J.side (!dir)).toFinset=S)
    (before : (I.side dir).toFinset=V) (after_ : (J.side dir).toFinset=T)
    {v : SpliceView} (edit : v.Valid V T) {lo hi : ℝ} (width : lo<hi)
    (beyond : ∀ x ∉ Icc lo hi, v.Outside x) {G H : Finset Shortcut}
    {old : List (SiteBand S V G)} {new_ : List (SiteBand S T H)}
    (first : SiteBand.Tiling U lo hi old) (last : SiteBand.Tiling W lo hi new_)
    (modelOld : RoofSite S V U G lo hi) (modelNew : RoofSite S T W H lo hi)
    (cutsOld : ∀ k ∈ G, k.Local (upperClosure S) (upperClosure V))
    (cutsNew : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (domOld : ∀ x ∈ Icc lo hi, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain V) x)
    (domNew : ∀ x ∈ Icc lo hi, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x) :
    let a := bandTags lo hi old
    let b := bandTags lo hi new_
    (a \ b) ∪ (I.sideSet \ J.sideSet) = I.eventSet \ J.eventSet ∧
      (b \ a) ∪ (J.sideSet \ I.sideSet) = J.eventSet \ I.eventSet := by
  have bounds (K : Inputs) (g : GeneralPosition K.points) (dis : Disjoint K.left.toFinset K.right.toFinset)
      (A B : Finset Point) (sa : (K.side (!dir)).toFinset=A) (sb : (K.side dir).toFinset=B) :
      GeneralPosition (A ∪ B : Finset Point) ∧ Disjoint A B := by
    subst A; subst B
    cases dir
    · exact ⟨by simpa only [Inputs.points,Inputs.side,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,Finset.union_comm] using g,dis.symm⟩
    · exact ⟨g,dis⟩
  obtain ⟨go_,do_⟩ := bounds I gi di S V sameOld before
  obtain ⟨gn,dn⟩ := bounds J gj dj S T sameNew after_
  have fOld (z : Tagged) (f : z.tag=.finite) := finite_member oi gi di dir f
  have fNew (z : Tagged) (f : z.tag=.finite) := finite_member oj gj dj dir f
  rw [sameOld,before] at fOld
  rw [sameNew,after_] at fNew
  have a (z) : z ∈ bandTags lo hi old ↔ z.tag=.finite ∧ z.point.1∈Icc lo hi ∧ z ∈ I.eventSet := by
    rw [band_finite first modelOld width cutsOld go_ do_ domOld]
    by_cases f : z.tag=.finite <;> simp [f,fOld]
  have b (z) : z ∈ bandTags lo hi new_ ↔ z.tag=.finite ∧ z.point.1∈Icc lo hi ∧ z ∈ J.eventSet := by
    rw [band_finite last modelNew width cutsNew gn dn domNew]
    by_cases f : z.tag=.finite <;> simp [f,fNew]
  have away (z : Tagged) (f : z.tag=.finite) (out : z.point.1∉Icc lo hi) : z ∈ I.eventSet ↔ z ∈ J.eventSet := by
    rw [fOld z f,fNew z f,edit.outside_graph (beyond _ out)]
  exact ⟨difference oi oj gi gj di dj a b away,difference oj oi gj gi dj di b a (fun z f o => (away z f o).symm)⟩

/-- Run Phase I on the archived cells, then extract both differences
from its own output handles. The source neighbors bound the edited columns. -/
theorem from_repair {I J : Inputs} (dir : Bool) (oi : I.Legal) (oj : J.Legal)
    (gi : GeneralPosition I.points) (gj : GeneralPosition J.points)
    (di : Disjoint I.left.toFinset I.right.toFinset) (dj : Disjoint J.left.toFinset J.right.toFinset)
    {S V T U : Finset Point} (sameOld : (I.side (!dir)).toFinset=S) (sameNew : (J.side (!dir)).toFinset=S)
    (before : (I.side dir).toFinset=V) (after_ : (J.side dir).toFinset=T)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    {G H : Finset Shortcut} {table : CandidateTable S} {p q : SiteEnd S V G} (sites : Sites table p q)
    (W : EdgeWindows S U) (arr : ColumnArray (UpperChain U))
    (valid : ∀ x∈Icc p.point.1 q.point.1, arr.Valid x)
    (width : p.point.1<q.point.1) (lo : p.point.1≤l.1) (hi : r.1≤q.point.1)
    (modelOld : RoofSite S V (discretize V G) G p.point.1 q.point.1)
    (modelNew : RoofSite S T U H p.point.1 q.point.1)
    (shrink : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) G)
    (cutsOld : ∀ k ∈ G, k.Local (upperClosure S) (upperClosure V))
    (cutsNew : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (domOld : ∀ x ∈ Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain V) x)
    (domNew : ∀ x ∈ Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x) :
    ∃ (a : Updated T U H p) (F : List (SiteBand S T H)), Pass W sites a arr F ∧ SiteBand.Tiling U p.point.1 q.point.1 F ∧
      let old := bandTags p.point.1 q.point.1 sites.bands
      let now := bandTags p.point.1 q.point.1 F
      (old \ now) ∪ (I.sideSet \ J.sideSet) = I.eventSet \ J.eventSet ∧
      (now \ old) ∪ (J.sideSet \ I.sideSet) = J.eventSet \ I.eventSet := by
  obtain ⟨a,F,_,run,tiling,_⟩ := Historical.repair W sites arr valid modelNew shrink
  have beyond (x : ℝ) (off : x ∉ Icc p.point.1 q.point.1) : v.Outside x := by
    by_cases first : x<p.point.1
    · exact .inl ⟨l,left,first.trans_le lo⟩
    · exact .inr ⟨r,right,hi.trans_lt (lt_of_not_ge (fun last => off ⟨le_of_not_gt first,last⟩))⟩
  exact ⟨a,F,run,tiling,from_tilings dir oi oj gi gj di dj sameOld sameNew before after_ edit width beyond
    sites.tiling tiling modelOld modelNew cutsOld cutsNew domOld domNew⟩

end DCH.Merger.CertificateEventDelta
