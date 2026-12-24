module

public import DCH.Merger.Machine.LostEqualityInterior

/-! Identify the records needed for each draft. Forward cells
carry only a marker. Both operands of a reversed cell are faces in
the closed guard range. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open BridgeCode.Capture
open CertificateDifference (Column Proposal)
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
  {a b : SiteEnd S T G} {w : Sites table a b} {q : Point}

variable {faces : Point→EndRow} {z : Draft} {u v : EndRow}

theorem draft_contact (m : z∈drafts faces w) (e : z.ends=some (u,v)) :
    ∃l r : EdgeEquality S T G,SiteEnd.equality l∈a::w.records ∧
      SiteEnd.equality r∈a::w.records ∧ u=faces l.point ∧ v=faces r.point := by
  induction w with
  | done => cases m
  | @step a h b cell tail ih =>
    rcases List.mem_cons.mp m with rfl|mz
    · cases cell with
      | forward => cases e
      | reverse l r _ _ =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
        exact ⟨l,r,List.mem_cons_self,.tail _ List.mem_cons_self,rfl,rfl⟩
    · obtain ⟨l,r,x,y,id,id'⟩ := ih mz
      exact ⟨l,r,.tail _ x,.tail _ y,id,id'⟩

theorem draft_crossing (m : z∈drafts faces w) (entry : q∈crossingOf z.key) : q∈w.rightCrossings := by
  have key := List.mem_map_of_mem (f:=Draft.key) m
  rw [draft_keys] at key
  obtain ⟨x,mx,k⟩ := List.mem_map.mp key
  exact List.mem_filterMap.mpr ⟨x,mx,k.symm ▸ entry⟩

theorem draft_ready {h : Storage} {P : Set ℕ} {pub : Point→EndRow} (m : z∈drafts faces w)
    (stored : ∀g : EdgeEquality S T G,SiteEnd.equality g∈a::w.records → (faces g.point).Stored h)
    (markers : ∀q∈w.rightCrossings,(pub q).addr∉P ∧ Column h ((pub q).addr,(pub q).column) ∧
      RefAt h (pub q).addr) : z.Ready h P pub := by
  refine ⟨?_,fun p mp => let r := markers p (draft_crossing m mp); ⟨r.1,r.2.1⟩,
    fun p mp => (markers p (draft_crossing m mp)).2.2⟩
  intro u v ends
  obtain ⟨l,r,ml,mr,rfl,rfl⟩ := draft_contact m ends
  exact ⟨stored l ml,stored r mr⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
