module

public import DCH.Merger.Machine.LostEqualityStableEdge

/-! Tiling completeness puts every strictly interior equality in the
callback stream. Its measured source pair supplies the facing edge for
the edited direction, in either orientation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open BridgeCode.Capture
open CertificateDifference (Column Proposal)
open LostEquality Overlay GuardIndex CertificateEventDelta
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
  {a b : SiteEnd S T G} {w : Sites table a b} {q : Point}

theorem interior_complete (w : Sites table a b)
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀k∈G,k.Local (upperClosure S) (upperClosure T))
    (dom : ∀x∈Set.Icc a.point.1 b.point.1,InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (g : EdgeEquality S T G) (range : a.point.1<g.point.1 ∧ g.point.1<b.point.1) :
    g.point∈interior w := by
  have width := range.1.trans range.2
  have domains := dom _ ⟨range.1.le,range.2.le⟩
  have found : finiteTag g.point∈bandTags a.point.1 b.point.1 w.bands := by
    rw [band_finite w.tiling (RoofSite.on_domains gp dis cuts dom) width cuts gp dis dom]
    exact ⟨rfl,⟨range.1.le,range.2.le⟩,
      ((upperHull_iff_graph_or_ray g.point).mp g.front).resolve_right (fun ray => ray.2.1 domains.1),
      ((upperHull_iff_graph_or_ray g.point).mp ((front_unchanged cuts g.inner).mp g.facing)).resolve_right
        (fun ray => ray.2.1 domains.2)⟩
  rw [←w.crossing_tags width,List.mem_toFinset,List.mem_map] at found
  obtain ⟨z,m,id⟩ := found
  have eq : z=g.point := congrArg (fun y : Tagged => y.point) id
  subst z
  obtain ⟨v,mv,entry⟩ := List.mem_filterMap.mp m
  apply interior_of_lt _ range.2
  rcases List.mem_cons.mp mv with rfl|mv
  · cases v with
    | selected => simp [ownerKey,crossingOf] at entry
    | equality e =>
      have same : e.point=g.point := by simpa [ownerKey,crossingOf] using entry
      exact (range.1.ne (congrArg Prod.fst same)).elim
  exact List.mem_filterMap.mpr ⟨v,mv,entry⟩

theorem source_adjacent {xs : List Physical.Cell} {u v : Physical.Cell} {x : ℝ}
    (source : CertificateDifference.Sweep.SourceEdge xs u v) (pts : xs.map Physical.Cell.point=UpperChain T)
    (span : x∈Set.Ioo u.point.1 v.point.1) :
    Adjacent (upperVertices T) u.point v.point := by
  have mem := source.edge
  rw [CertificateDifference.Sweep.model,pts] at mem
  obtain ⟨_,same|adj⟩ := edge_shape (upperChain_increasing T) mem
  · exact ((span.1.trans span.2).ne (congrArg Prod.fst same)).elim
  · simpa only [Adjacent,Finset.mem_coe,List.mem_toFinset,mem_upperChain] using adj

theorem FaceFor.facing {h : Storage} {o : OwnerPair} {side : Bool} {p : Proposal}
    {src : Bool→List Physical.Cell} {row : EndRow} {g : EdgeEquality S T G}
    (snapshot : FaceFor h o side p g.point.1 row)
    (pts : (src side).map Physical.Cell.point=UpperChain T)
    (pair : CertificateDifference.Sweep.SourcePair (src false) (src true) p)
    (hit : p.edges.Meets g.point.1) : Facing g row.pair := by
  rw [EndRow.pair,snapshot.edge]
  cases side
  · exact ⟨source_adjacent pair.left pts hit.1.1,hit.1.1⟩
  · exact ⟨source_adjacent pair.right pts hit.1.2,hit.1.2⟩

theorem FaceFor.sources {h : Storage} {o : OwnerPair} {side : Bool} {p : Proposal}
    {src : Bool→List Physical.Cell} {row : EndRow} {x : ℝ} (snapshot : FaceFor h o side p x row)
    (pair : CertificateDifference.Sweep.SourcePair (src false) (src true) p) :
    ∀z∈row.edge,z.1∈src false++src true ∧ z.2∈src false++src true := by
  intro z m
  rw [snapshot.edge] at m
  obtain rfl := Option.some.inj m
  cases side
  · exact ⟨List.mem_append_left _ pair.left.members.1,List.mem_append_left _ pair.left.members.2⟩
  · exact ⟨List.mem_append_right _ pair.right.members.1,List.mem_append_right _ pair.right.members.2⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
