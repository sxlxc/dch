module

public import DCH.Merger.Machine.ReplacePriorFields

/-! Isolation of the directory and all current event records through
reclamation and public stitching. In particular, an untouched finite
event is protected even though it is absent from both queues. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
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

structure BridgeEntry.DispatchInput.Result.Kept (run : arg.Result u qs now) (j : ℕ) : Prop where
  public_ : ¬post.publicRow j
  slots : ∀q g,room q g≠j
  kept : j∉drop_

theorem BridgeEntry.DispatchInput.Result.directory_kept (run : arg.Result u qs now)
    (prior_ : arg.PriorFields) (layout : RetirementLayout post prior room) : run.Kept dir := by
  have pub : ¬post.publicRow dir := fun m => (arg.rows.reserved dir m).2.1 rfl
  have off (q g) := (arg.rows.slots q g).2
  refine ⟨pub,off,?_⟩
  intro m
  simp only [discarded,List.mem_append] at m
  rcases m with (a|b)|c
  · exact pub (.inr (.inr a))
  · exact (ent.outside_retired layout pub off).2 b
  · have keys := (arg.archive.retired_addresses arg.support run.prep).1
    obtain ⟨x,mx,eq⟩ := Finset.mem_image.mp (keys ▸ List.mem_toFinset.mpr c)
    exact prior_.private_ x (Finset.mem_sdiff.mp mx).1 eq

theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.event_kept (idx : done_.Reindexed z dest)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (layout : RetirementLayout post prior room)
    (a) (ma : a∈(J).eventSet) : run.Kept (dest a) := by
  have result {i} (origin : EventOrigin I (J) s addr born i) (off : ∀q f,room q f≠i) : run.Kept i :=
    ⟨arg.rows.away origin,off,run.event_kept layout origin off⟩
  by_cases was_ : a∈I.eventSet
  · rw [idx.next.common a was_ ma]
    exact result (.inr (.inr ⟨_,was_,ma,rfl⟩)) (arg.rows.events a was_).2.2
  by_cases finite : a.tag=.finite
  · have req : a∈requests I (J) p := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ma,was_⟩)
    obtain ⟨q,mq,rfl⟩ := run.queue.complete a req finite
    rw [←idx.next.finite q mq]
    exact result (finite_origin (run.finite q mq)) (run.queue.valid q mq).private_
  · obtain ⟨i,e,me,rfl⟩ := ray_present legal.result gp' ex' run.current ma finite
    rw [←idx.next.ray i e me]
    exact result (arg.archive.ray_origin ok legal gp gp' ex ex' run.current me (run.ray i e me)) (run.rayLayout.private_ i e me)

theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.Returned.copy_private (ret : published.Returned h)
    (legal : LegalReplace I d p L) (gone : p∉(J).points) {i} (kept : run.Kept i) (f) : read h i f=read y.heap i f := by
  rw [ret.exact_]
  exact (post.edit_frame legal gone _ i f (.inl (fun _ m eq => kept.public_ (eq.symm ▸
    post.public_handle (upperVertices_subset _ (mem_upperChain.mp m)))))).trans
      (published.frame _ _ (.inl (fun q _ => Ne.symm (kept.slots q false))))

theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.Returned.copy_before (ret : published.Returned h)
    (legal : LegalReplace I d p L) (gone : p∉(J).points) (gp' : GeneralPosition (J).points) (ex' : exclusive (J))
    {i} (kept : run.Kept i) (f)
    (safe : (∀q∈qs,i≠q.id) ∧ (∀b,∀e∈now b,i≠e.addr) ∨ f≠2 ∧ f≠3) :
    read h i f=read u.heap i f :=
  (ret.copy_private legal gone kept f).trans (done_.read_same legal.result gp' ex' i kept.kept f safe
    (.inl (fun q _ g => Ne.symm (kept.slots q g))) (.inl (fun _ m eq => kept.public_ (eq.symm ▸
      post.public_handle (upperVertices_subset _ m)))))

theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.Returned.directory_fields (ret : published.Returned h)
    (legal : LegalReplace I d p L) (gone : p∉(J).points) (gp' : GeneralPosition (J).points) (ex' : exclusive (J))
    (prior_ : arg.PriorFields) (layout : RetirementLayout post prior room) (f) :
    read h dir f=read u.heap dir f := by
  apply ret.copy_before legal gone gp' ex' (run.directory_kept prior_ layout) _ (.inl ?_)
  exact ⟨fun q mq => Ne.symm (Column.ne_directory (run.queue.valid q mq).column run.rays.cache),
    fun i e me => Ne.symm (row_ne_dir run.rays.cache (run.rays.stored i e me))⟩

theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.Returned.master (ret : published.Returned h)
    (legal : LegalReplace I d p L) (gone : p∉(J).points) (prior_ : arg.PriorFields) :
    read h root 0=some (.ptr dir) := by
  have pub : root∈active := active_cases.mpr (.inl List.mem_cons_self)
  rw [ret.exact_]
  have before := (arg.source _ pub 0 (by decide) (by decide)).trans (ent.active _ pub _ (by decide))
  exact (post.edit_frame legal gone _ root 0 (.inr (by decide))).trans
    ((published.frame _ _ (.inr (by decide))).trans
      ((done_.fields _ pub _ (by decide) (by decide)).trans (before.symm.trans prior_.master)))

end DCH.Merger.Physical.PaperReplace
