module

public import DCH.Merger.Machine.BridgePersistentFaces
public import DCH.Merger.CertificateEventDelta

/-! A transverse equality that remains above the same mixed bridge keeps
both facing source vertices. Only the far ends of its supporting edges
can change when the source shrinks. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set Overlay CertificateEventDelta
open scoped Classical

variable {I : Inputs} {d : Bool} {p : Point} {L : List Point}
local notation "J" => I.replace d p L

theorem side_shrinks (legal : LegalReplace I d p L) (g : Bool) :
    upperClosure ((J).side g).toFinset⊆upperClosure (I.side g).toFinset := by
  by_cases edit : g=d
  · exact edit ▸ legal.shrinking
  · have flip : g=(!d) := by cases g <;> cases d <;> simp_all
    rw [flip,show (J).side (!d)=I.side (!d) from fixedSide ..]

theorem old_face_stays (legal : LegalReplace I d p L) (gone : p∉(J).points) (ex : exclusive (J))
    {e : Point×Point} (old : Adjacent (upperVertices I.points) e.1 e.2) (now : Adjacent (upperVertices (J).points) e.1 e.2)
    (g : Bool) {x : Point} (m : x∈(I.side g).toFinset) (w : x.1∈Icc e.1.1 e.2.1) :
    x∈((J).side g).toFinset := by
  have inside : x∈I.points := side_union I g ▸ Finset.mem_union_left (I.side (!g)).toFinset m
  exact List.mem_toFinset.mpr ((retainedSide inside (old_edge_away legal gone old now w) ex g).mpr (List.mem_toFinset.mp m))

theorem retained_transverse (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition (J).points) (ex : exclusive (J)) (g : Bool) {e : Point×Point} {a b u v z : Point}
    (old : Adjacent (upperVertices I.points) e.1 e.2) (now : Adjacent (upperVertices (J).points) e.1 e.2)
    (left : e.1∈(I.side g).toFinset) (right : e.2∈(I.side (!g)).toFinset)
    (au : Adjacent (upperVertices (I.side g).toFinset) a u) (vb : Adjacent (upperVertices (I.side (!g)).toFinset) v b)
    (ax : z.1∈Ioo a.1 u.1) (bx : z.1∈Ioo v.1 b.1) (ay : z.2=edgeHeight a u z.1) (by_ : z.2=edgeHeight v b z.1)
    (slope : edgeSlope a u<edgeSlope v b) (span : z.1∈Ioo e.1.1 e.2.1) (still : finiteTag z∈(J).eventSet) :
    BridgeEvent ((J).side g).toFinset ((J).side (!g)).toFinset e.1 e.2 a b := by
  have event := BridgeEvent.transverse (l:=e.1) (r:=e.2) u v z au vb ax bx ay by_ slope span
  obtain ⟨av,bv,la,ab,br,_,_⟩ := event.sources ((side_union I g).symm ▸ old) left right
  have a' := old_face_stays legal gone ex old now g (upperVertices_subset _ av) ⟨la,ab.le.trans br⟩
  have b' := old_face_stays legal gone ex old now (!g) (upperVertices_subset _ bv) ⟨la.trans ab.le,br⟩
  obtain ⟨⟨y,my,yz⟩,x,mx,xz⟩ := (finite_member legal.result gp ex g rfl).mp still
  have sy := (upperHull_iff_graph_or_ray _).mpr (.inl ⟨y,my,yz⟩)
  have sx := (upperHull_iff_graph_or_ray _).mpr (.inl ⟨x,mx,xz⟩)
  have sep : Disjoint ((J).side g).toFinset ((J).side (!g)).toFinset := by cases g;exact ex;exact ex.symm
  have geo := (side_union (J) g).symm ▸ gp
  obtain ⟨al,xin⟩ := proper_edge geo sep mx xz sy
  obtain ⟨be,yin⟩ := proper_edge (Finset.union_comm ((J).side g).toFinset ((J).side (!g)).toFinset ▸ geo) sep.symm my yz sx
  have small (i : Bool) : NoThreeCollinear ((J).side i).toFinset := (gp.mono (fun _ m => side_union (J) i ▸ Finset.mem_union_left _ m)).triples
  have heq₁ := ay.symm.trans xz.2
  have heq₂ := by_.symm.trans yz.2
  obtain va := (common_faces (side_shrinks legal g) (small g) au al ax xin heq₁).1 a'
  obtain vb' := (common_faces (side_shrinks legal (!g)) (small (!g)) vb be bx yin heq₂).2 b'
  have first := (common_support (side_shrinks legal g) au al xin heq₁).1
  have last := (common_support (side_shrinks legal (!g)) vb be yin heq₂).1
  rw [va,vb'];exact .transverse x.r y.l z al be xin yin xz.2 yz.2 (first ▸ last ▸ slope) span

end DCH.Merger.Physical.BridgeCode
