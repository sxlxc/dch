module

public import DCH.Merger.Machine.ReplaceSiteFrame
public import DCH.Merger.Machine.ReplacePatchBudget

/-! Protect the line 16 incidence slots and stamp words of the
first room. The bridge incidence index uses the other room.
Public finite handles retain their queue-link type on field one. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s u y z : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old now : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {qs : List Ticket}
  {arg : ent.DispatchInput s dir addr old lost born} {run : arg.Result u qs now}
  {done_ : run.Drained y} {dest : Tagged→ℕ} {published : done_.Reindexed z dest}
local notation "ctx_" => ent.scheduledContext old lost
local notation "drop_" => discarded post prior (Context.retiredIds ctx_)
local notation "active" => activeRows root l r (post.chain false) (post.chain true) post.loc
variable {h : Storage}
  {returned : published.Returned h}
local notation "curr" => (fun g => post.chain g)


theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.Returned.owner_room (ret : published.Returned h)
    (ok : I.Legal) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (layout : RetirementLayout post prior room)
    {x} (m : x∈(J).points) (f : Fin F) (mf : 4≤f.val) :
    read h (room x true) f=read s.heap (room x true) f := by
  have old_ (z) (mz : z∈I.eventSet) := (arg.rows.events z mz).2.2 x true
  have other (q) (mq : q∈upperVertices (J).points) : room x true≠room q false := by
    intro eq
    have a := (ent.unique x (post.coord_of_point m) q (post.coord_of_vertex mq) true false eq).2
    contradiction
  have miss (k : Fin F) (small : k.val<4) : f≠k := by rintro rfl;omega
  refine (ret.roomFrame _ m true f).trans ((published.frame _ _ (.inl other)).trans
    ((done_.read_same legal.result gp' ex' _ (run.room_kept layout m true) f
      (.inr ⟨miss _ (by decide),miss _ (by decide)⟩)
      (.inr ⟨miss _ (by decide),miss _ (by decide),miss _ (by decide)⟩)
      (.inl (fun _ mx => Ne.symm (ent.public_away layout (post.public_handle (upperVertices_subset _ mx)) m true)))).trans ?_))
  refine run.frame _ (arg.rows.slots x true).1 f (.inl (arg.rows.slots x true).2) (.inl ?_) (.inl ?_) (.inl ?_) (.inl ?_)
  · exact fun _ z mz => old_ z (Finset.mem_filter.mp (Finset.mem_inter.mp mz).1).1
  · intro q mq eq
    exact Bool.false_ne_true (ent.room_match layout mq m eq.symm).2
  · intro i e me
    have hit := (old_lost me).1
    rw [arg.archive.rayId i e hit]
    exact old_ _ (arg.archive.old_event ok gp ex hit)
  · intro q mq
    have old_ : q∈I.visible := post.guards.publicCut ▸ List.mem_append_right _ (.tail _ (List.mem_of_head? mq))
    exact Ne.symm (ent.public_away layout (post.old_handle old_) m true)

theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.current_name (idx : done_.Reindexed z dest)
    (legal : LegalReplace I d p L) (gp' : GeneralPosition (J).points) (ex' : exclusive (J))
    {pub : Point→EndRow} (located : ∀z∈finiteTags I,(pub z.point).addr=addr z)
    (names : ∀r∈born,r.1=(pub (atColumn ((J).side (!d)).toFinset r.2).point).addr)
    (a) (ma : a∈finiteTags (J)) : (pub a.point).addr=dest a := by
  obtain ⟨now_,tag⟩ := Finset.mem_filter.mp ma
  by_cases past : a∈I.eventSet
  · rw [idx.next.common _ past now_];exact located _ (Finset.mem_filter.mpr ⟨past,tag⟩)
  have req : a∈requests I (J) p := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨now_,past⟩)
  obtain ⟨q,mq,rfl⟩ := run.queue.complete a req tag
  have member := ((run.finite_identity legal.result gp' ex' mq).resolve_left (fun b => past b.1)).2
  obtain ⟨r,mr,id⟩ := List.mem_map.mp member
  have label := (run.birth_tag legal.result gp' ex' mq mr id.symm).1
  rw [←idx.next.finite _ mq,label]
  exact (names _ mr).symm.trans id

theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.Returned.current_column (ret : published.Returned h)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (layout : RetirementLayout post prior room)
    {a} (ma : a∈(J).eventSet) (col : Column s.heap (dest a,a.point.1)) (ref : RefAt s.heap (dest a)) :
    Column h (dest a,a.point.1) ∧ RefAt h (dest a) := by
  have off := Column.ne_directory col arg.archive.cache
  obtain ⟨b,pos,num,den⟩ := col
  have live := Retained.read_live num
  have kept := published.event_kept ok legal gp gp' ex ex' layout a ma
  have field (f : Fin F) (m : f∈[0,1,7]) : read h (dest a) f=read s.heap (dest a) f := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> exact (ret.copy_before legal gone gp' ex' kept _ (.inr (by decide))).trans
      (run.frame _ live _ (.inl off) (.inr (by decide)) (.inr (by decide)) (.inr (by decide)) (.inr (by decide)))
  exact ⟨⟨b,pos,(field 0 (by decide)).trans num,(field 7 (by decide)).trans den⟩,ref.copy (field 1 (by decide))⟩

end DCH.Merger.Physical.PaperReplace
