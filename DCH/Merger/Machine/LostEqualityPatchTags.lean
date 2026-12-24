module

public import DCH.Merger.ReestablishPatchCrossings
public import DCH.Merger.Machine.CertificateFullDelta
public import DCH.Merger.ReestablishCertificatePair

/-! On a bracketed replacement the difference of the two local marked
intervals is exactly the global finite-event difference on either side. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open Historical Overlay GuardIndex CertificateEventDelta Set
open BridgeCode.CertificateDifference (finiteTags)
open scoped Classical
variable {I : Inputs} {d : Bool} {p : Point} {L : List Point}
local notation "J" => Inputs.replace I d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

theorem patch_tags (ok : I.Legal) (legal : LegalReplace I d p L)
    (gi : GeneralPosition I.points) (gj : GeneralPosition (J).points)
    (di : Disjoint I.left.toFinset I.right.toFinset) (dj : Disjoint (J).left.toFinset (J).right.toFinset)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    {G : Finset Shortcut} {table : CandidateTable S} {a b c e : SiteEnd S V G}
    {whole : Sites table a b} {part : whole.Local c e} {start last : SiteEnd S T G}
    {after_ : Sites table start last} {n} (patch : ArchivePatch part after_ n)
    (first : start.point=a.point) (final_ : last.point=b.point) (width : a.point.1<b.point.1)
    (lo : a.point.1≤l.1) (hi : r.1≤b.point.1)
    (cutsOld : ∀k∈G,k.Local (upperClosure S) (upperClosure V)) (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure T))
    (dom : ∀x∈Icc a.point.1 b.point.1,InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x) :
    let xs := (patch.old.localPart.live.rightCrossings.map finiteTag).toFinset
    let ys := (patch.window.live.rightCrossings.map finiteTag).toFinset
    xs\ys=finiteTags I\finiteTags J ∧ ys\xs=finiteTags J\finiteTags I := by
  have fixed : ((J).side (!d)).toFinset=S := by cases d <;> rfl
  have bounds (K : Inputs) (gp : GeneralPosition K.points) (dis : Disjoint K.left.toFinset K.right.toFinset) :
      GeneralPosition ((K.side (!d)).toFinset∪(K.side d).toFinset : Finset Point) ∧ Disjoint (K.side (!d)).toFinset (K.side d).toFinset := by
    cases d
    · exact ⟨by simpa only [Inputs.points,Inputs.side,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,Finset.union_comm] using gp,dis.symm⟩
    · exact ⟨gp,dis⟩
  obtain ⟨oldG,oldD⟩ := bounds I gi di
  obtain ⟨newG,newD⟩ := bounds J gj dj
  rw [fixed] at newG newD
  have domOld (x) (m : x∈Icc a.point.1 b.point.1) := And.intro (dom x m).1 (span_before legal.shrinking (dom x m).2)
  have beyond (x : ℝ) (off : x∉Icc a.point.1 b.point.1) : v.Outside x := by
    by_cases near : x<a.point.1
    · exact .inl ⟨l,left,near.trans_le lo⟩
    · exact .inr ⟨r,right,hi.trans_lt (lt_of_not_ge (fun y => off ⟨le_of_not_gt near,y⟩))⟩
  have ranges := after_.tiling
  rw [first,final_] at ranges
  obtain ⟨retired,emitted⟩ := from_tilings d ok legal.result gi gj di dj rfl fixed rfl rfl edit width beyond
    whole.tiling ranges (RoofSite.on_domains oldG oldD cutsOld domOld) (RoofSite.on_domains newG newD cuts dom) cutsOld cuts domOld dom
  have equalSides := unchanged_sides d ok legal.result rfl fixed rfl rfl edit left right (fun x m => (dom x m).1) beyond
  simp only [equalSides,Finset.sdiff_self,Finset.union_empty] at retired emitted
  have height : start.point.1<last.point.1 := by rw [first,final_];exact width
  have oldtags := whole.crossing_tags width
  have newtags := after_.crossing_tags height
  rw [first,final_] at newtags
  rw [←oldtags,←newtags] at retired emitted
  have move (X Y Z W : List Point) (same : X.toFinset\Y.toFinset=Z.toFinset\W.toFinset) :
      (X.map finiteTag).toFinset\(Y.map finiteTag).toFinset=(Z.map finiteTag).toFinset\(W.map finiteTag).toFinset := by
    ext t
    cases t with | mk u tag =>
    cases tag <;> simp [finiteTag];simpa using (Finset.ext_iff.mp same u)
  have finiteOnly (K H : Inputs) (X Y : List Point)
      (eq : (X.map finiteTag).toFinset\(Y.map finiteTag).toFinset=K.eventSet\H.eventSet) :
      (X.map finiteTag).toFinset\(Y.map finiteTag).toFinset=finiteTags K\finiteTags H := by
    ext t
    by_cases f : t.tag=.finite
    · rw [eq];simp [finiteTags,f]
    · have missing (z : List Point) : t∉(z.map finiteTag).toFinset := by
        rintro h
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
        exact f rfl
      simp [missing,finiteTags,f]
  exact ⟨(move _ _ _ _ patch.local_differences.1).symm.trans (finiteOnly _ _ _ _ retired),
    (move _ _ _ _ patch.local_differences.2).symm.trans (finiteOnly _ _ _ _ emitted)⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
