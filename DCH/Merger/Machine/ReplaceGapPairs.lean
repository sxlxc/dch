module

public import DCH.Merger.Machine.ReplaceCrossingPairs

/-! At the optional horizontal gap the algorithm either publishes a
new pair, reuses the old terminals with new faces or keeps an old gap
unchanged. A missing gap leaves the whole state alone. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open scoped Classical


variable {I : Inputs} {d : Bool} {p : Point} {L pre post : List Point} {W : Context} {h k : Storage}
local notation "K" => I.replace d p L

theorem idle_edge (legal : LegalReplace I d p L) (gone : p∉(K).points) (cut : I.visible=pre++p::post) (ex : exclusive (K))
    {e} (arc : PublicArc (K) e) (idle : ¬Needed I (K) post e) : PublicArc I e := by
  have assigned : Assigned (K) (gapColumn e.1) e := ⟨arc.1,⟨le_rfl,arc.1.2.2.1⟩,arc.2⟩
  exact outside_edge legal gone cut ex assigned (fun yes => idle (GapBinding.needed_of_active legal gone cut assigned yes))

theorem gap_pairs {job} (last : GapResult W I (K) post h k job)
    (legal : LegalReplace I d p L) (gone : p∉(K).points) (cut : I.visible=pre++p::post)
    (layout : ArcLayout (K) W) (v : ArcState I (K) W h) :
    ArcPass I (K) W h k ∧
      ∀e,gapPartner (K) e → ResidentPair (K) W.xs W.room k e ∨ gapPartner I e := by
  by_cases any : ∃e,gapPartner (K) e
  · obtain ⟨e,gap⟩ := any
    have cur : PublicArc (K) e := ⟨gap.1,gap.2.1⟩
    have reduce_ (m : ResidentPair (K) W.xs W.room k e ∨ gapPartner I e) (a) (ma : gapPartner (K) a) :
        ResidentPair (K) W.xs W.room k a ∨ gapPartner I a := (gap_partner_unique gap ma) ▸ m
    obtain ⟨test,g,a,b,atA,atB,_,effect⟩ := last.2.2 e gap
    split at effect
    · have prev (no : job.isSome=false) : ContactsAt W h g e := by
        have idle : ¬Needed I (K) post e := fun m => Bool.noConfusion (no.symm.trans (test.mpr m))
        obtain ⟨_,_,px,py,lo,hi,_⟩ := effect.slots
        obtain ⟨left,right⟩ := sides_from_slots px py lo hi
        exact v.contacts e (idle_edge legal gone cut layout.exclusive_ cur idle) cur g left right
      obtain ⟨x,mx,y,my,px,py,lo,hi,l,r⟩ := effect.resident prev
      have a₀ := List.mem_of_getLast? atA
      have b₀ := List.mem_of_head? atB
      have pair : ResidentPair (K) W.xs W.room k e :=
        ⟨g,⟨a,b,y⟩,⟨b,a,x⟩,⟨py,px,lo,hi,⟨a₀,b₀,my⟩,⟨b₀,a₀,mx⟩⟩,l,r⟩
      refine ⟨v.publish layout cur pair ?_,reduce_ (.inl pair)⟩
      intro q mq f off j mj
      apply (gap_frame last).2
      intro u mu
      rw [gap_partner_unique mu gap]
      exact ⟨.inl (layout.off cur mq off),.inr (by omega)⟩
    · exact ⟨effect.1.symm ▸ v.skip,reduce_ (.inr effect.2)⟩
  · obtain rfl := (last.2.1 (not_exists.mp any)).1
    exact ⟨v.skip,fun e m => (any ⟨e,m⟩).elim⟩

theorem PublicArc.owner {I : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    {e} (arc : PublicArc I e) :
    (∃z∈I.eventSet,RequestQueue.partner I z=e) ∨ gapPartner I e := by
  have one (z : Tagged) (g : z.Genuine I.left.toFinset I.right.toFinset)
      (span : z.tag.InSpan e.1 e.2 z.point.1) : ∃z∈I.eventSet,RequestQueue.partner I z=e := by
    have m := ((eventSet_spec ok gp ex).1 z).mpr g
    have ass := RequestQueue.partner_spec ok gp ex m
    exact ⟨z,m,event_edge_unique upperVertex_x_injective ass.1 arc.1 z.tag ass.2.1 span⟩
  rcases arc.2 with a|a
  · rcases tag_cover gp ex arc.1 a.1 a.2.2.1 with ⟨z,g,sp⟩|gap
    · exact .inl (one _ g sp)
    · exact .inr ⟨arc.1,arc.2,false,gap⟩
  · rcases tag_cover ((Finset.union_comm I.left.toFinset I.right.toFinset).symm ▸ gp) ex.symm
      ((Finset.union_comm I.left.toFinset I.right.toFinset).symm ▸ arc.1) a.1 a.2.2.1 with ⟨z,g,sp⟩|gap
    · exact .inl (one _ (genuine_swap g) sp)
    · exact .inr ⟨arc.1,arc.2,true,gap⟩

end DCH.Merger.Physical.PaperReplace
