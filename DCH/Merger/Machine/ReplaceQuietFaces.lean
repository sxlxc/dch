module

public import DCH.Merger.Machine.ReplaceUnchangedRay

/-! Any event witnessing a stored face on an unrequested edge must
still be present. This identifies the same equality at the correct
half-open span, including the two tags of a singleton. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open Set CertificateEventDelta
open scoped Classical

variable {I : Inputs} {d : Bool} {p : Point} {L : List Point} {e : Point×Point}
local notation "J" => I.replace d p L

theorem oriented_genuine {K : Inputs} {z : Tagged} (g : Bool) :
    z.Genuine (K.side g).toFinset (K.side (!g)).toFinset ↔ z.Genuine K.left.toFinset K.right.toFinset := by
  cases g
  · exact Iff.rfl
  · exact ⟨genuine_swap,genuine_swap⟩

theorem Unvisited.persistent (same : Unvisited I (J) p e)
    (ok : I.Legal) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (g : Bool)
    {z : Tagged} (was_ : z.Genuine (I.side g).toFinset (I.side (!g)).toFinset)
    (span : z.tag.InSpan e.1 e.2 z.point.1) :
    z∈(J).eventSet ∧ z.Genuine ((J).side g).toFinset ((J).side (!g)).toFinset := by
  have m := ((eventSet_spec ok gp ex).1 z).mpr ((oriented_genuine (K:=I) g).mp was_)
  suffices cur : z∈(J).eventSet from ⟨cur,(oriented_genuine (K:=J) g).mpr (((eventSet_spec legal.result gp' ex').1 z).mp cur)⟩
  rcases same with ⟨x,mx,quiet,rfl⟩|⟨gap,_⟩
  · have held : x∈I.eventSet \ EventIndex.removeTags I (J) p :=
      (EventIndex.untouched_sets I (J) p).symm ▸ Finset.mem_sdiff.mpr ⟨mx,quiet⟩
    have before := (Finset.mem_sdiff.mp held).1
    have old := RequestQueue.partner_spec ok gp ex before
    rw [←(EventIndex.replacement_delta ok legal gp gp' ex ex').2.2 _ held] at span
    have eq := arc_unique_tag ok gp ex m before ⟨old.1,span,old.2.2⟩ old
    exact eq.symm ▸ mx
  · exact (Finset.notMem_empty z ((gap_no_events ok gp ex gap) ▸ m)).elim

theorem Unvisited.faces (same : Unvisited I (J) p e) (ok : I.Legal) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (cur : PublicArc (J) e) (g : Bool) {a b : Point}
    (l : e.1∈(I.side g).toFinset) (r : e.2∈(I.side (!g)).toFinset)
    (event : BridgeEvent (I.side g).toFinset (I.side (!g)).toFinset e.1 e.2 a b) :
    BridgeEvent ((J).side g).toFinset ((J).side (!g)).toFinset e.1 e.2 a b ∧ a≠p ∧ b≠p := by
  have old := same.common legal ok gp gp' ex ex'
  obtain ⟨av,bv,la,ab,br,_,_⟩ := event.sources ((side_union I g).symm ▸ old.1) l r
  have low : a.1∈Icc e.1.1 e.2.1 := ⟨la,ab.le.trans br⟩
  have high : b.1∈Icc e.1.1 e.2.1 := ⟨la.trans ab.le,br⟩
  have a' := old_face_stays legal gone ex' old.1 cur.1 g (upperVertices_subset _ av) low
  have b' := old_face_stays legal gone ex' old.1 cur.1 (!g) (upperVertices_subset _ bv) high
  have keep {z : Tagged} := same.persistent ok legal gp gp' ex ex' g (z:=z)
  have geo := (side_union (J) g).symm ▸ gp'
  have dis : Disjoint ((J).side g).toFinset ((J).side (!g)).toFinset := by cases g;exact ex';exact ex'.symm
  refine ⟨?_,old_edge_away legal gone old.1 cur.1 low,old_edge_away legal gone old.1 cur.1 high⟩
  cases event with
  | gap x y split last first => exact old_gap_faces legal gone ex' g old.1 cur.1 l r x y last first split
  | transverse u v z au vb ax bx ay by_ slope span =>
    have z₀ : (finiteTag z).Genuine (I.side g).toFinset (I.side (!g)).toFinset :=
      .inl ⟨rfl,edge_graph au ax ay,edge_graph vb bx by_⟩
    exact retained_transverse legal gone gp' ex' g old.1 cur.1 l r au vb ax bx ay by_ slope span (keep z₀ span).1
  | leftRay u au inside tip above first span =>
    have z₀ := ray_contact (left:=true) au inside tip above first
    obtain ⟨x,y,edge,inner,eq,_⟩ := kept_ray_faces (side_shrinks legal g) geo dis au inside b' (keep z₀ span).2
    rw [eq a']
    exact .leftRay y edge inner (upperVertex_persists (side_shrinks legal (!g)) tip b')
      (fun m => above (side_shrinks legal g m)) (kept_extreme (left:=true) (side_shrinks legal (!g)) first) span
  | rightRay v vb inside tip above last span =>
    have z₀ := ray_contact (left:=false) vb inside tip above last
    have swap := Finset.union_comm ((J).side g).toFinset ((J).side (!g)).toFinset ▸ geo
    obtain ⟨x,y,edge,inner,_,eq⟩ := kept_ray_faces (side_shrinks legal (!g)) swap dis.symm vb inside a'
      (genuine_swap (keep (genuine_swap z₀) span).2)
    rw [eq b']
    exact .rightRay x edge inner (upperVertex_persists (side_shrinks legal g) tip a')
      (fun m => above (side_shrinks legal (!g) m)) (kept_extreme (left:=false) (side_shrinks legal g) last) span

end DCH.Merger.Physical.PaperReplace
