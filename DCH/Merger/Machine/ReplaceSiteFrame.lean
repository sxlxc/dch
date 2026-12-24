module

public import DCH.Merger.Machine.ReplaceMarkedReturn

/-! The bridge queues and public splice preserve every word of a
private site or face. Reclamation cannot release such a record or
reuse it for a ray, including a ray born on this call. -/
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


structure SplicePost.SitePrivate (post : SplicePost was t I d p L root l r A B es xs slots)
    (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) (born : List Row) (j : ℕ) : Prop where
  public_ : ¬post.publicRow j
  slots : ∀q g,room q g≠j
  directory : j≠dir
  old : ∀z∈I.eventSet,j≠addr z
  fresh : j∉addresses born

theorem SplicePost.SitePrivate.away {j} (pr : post.SitePrivate room dir addr born j)
    (live : j∈s.heap.keys) {a} (origin : EventOrigin I (J) s addr born a) : j≠a := by
  rintro rfl
  rcases origin with fresh|new_|⟨z,m,_,eq⟩
  · exact pr.fresh fresh
  · exact new_ live
  · exact pr.old z m eq

theorem BridgeEntry.DispatchInput.Result.site_kept (run : arg.Result u qs now)
    (layout : RetirementLayout post prior room) {j} (pr : post.SitePrivate room dir addr born j) :
    run.Kept j := by
  refine ⟨pr.public_,pr.slots,?_⟩
  intro m
  simp only [discarded,List.mem_append] at m
  rcases m with (a|b)|c
  · exact pr.public_ (.inr (.inr a))
  · exact (ent.outside_retired layout pr.public_ pr.slots).2 b
  · have ids := (arg.archive.retired_addresses arg.support run.prep).1
    obtain ⟨x,mx,eq⟩ := Finset.mem_image.mp (ids ▸ List.mem_toFinset.mpr c)
    exact pr.old x (Finset.mem_sdiff.mp mx).1 eq.symm

theorem BridgeEntry.DispatchInput.Result.site_fields (run : arg.Result u qs now)
    (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    {j} (pr : post.SitePrivate room dir addr born j) (live : j∈s.heap.keys) (f) :
    read u.heap j f=read s.heap j f := by
  refine run.frame j live f (.inl pr.directory) (.inl ?_) (.inl (fun q _ => Ne.symm (pr.slots q false)))
    (.inl ?_) (.inl ?_)
  · exact fun _ z mz => pr.old _ (Finset.mem_filter.mp (Finset.mem_inter.mp mz).1).1
  · intro i e me
    have hit := (old_lost me).1
    exact (arg.archive.rayId i e hit) ▸ pr.old _ (arg.archive.old_event ok gp ex hit)
  · intro x mx eq
    have m : x∈I.visible := post.guards.publicCut ▸ List.mem_append_right _ (.tail _ (List.mem_of_head? mx))
    exact pr.public_ (eq.symm ▸ post.old_handle m)

theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.Returned.site (ret : published.Returned h)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (layout : RetirementLayout post prior room)
    {j} (pr : post.SitePrivate room dir addr born j) (live : j∈s.heap.keys) :
    j∈h.keys ∧ (∀f,read h j f=read s.heap j f) ∧ (∀a∈(J).eventSet,j≠dest a) := by
  have kept := run.site_kept layout pr
  have finite (q) (mq : q∈qs) := pr.away live (finite_origin (run.finite q mq))
  have ray (i) (e) (m : e∈now i) := pr.away live
    (arg.archive.ray_origin ok legal gp gp' ex ex' run.current m (run.ray i e m))
  refine ⟨?_,fun f => (ret.copy_before legal gone gp' ex' kept f (.inl ⟨finite,ray⟩)).trans
    (run.site_fields ok gp ex pr live f),?_⟩
  · rw [ret.keys,published.keys,done_.live]
    exact Finset.mem_sdiff.mpr ⟨run.keys _ live,fun m => kept.kept (List.mem_toFinset.mp m)⟩
  · intro a m
    by_cases before_ : a∈I.eventSet
    · rw [published.next.common _ before_ m];exact pr.old _ before_
    by_cases tag : a.tag=.finite
    · have req : a∈requests I (J) p := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨m,before_⟩)
      obtain ⟨q,mq,rfl⟩ := run.queue.complete a req tag
      rw [←published.next.finite _ mq];exact finite q mq
    · obtain ⟨i,e,me,rfl⟩ := ray_present legal.result gp' ex' run.current m tag
      rw [←published.next.ray i e me];exact ray i e me

end DCH.Merger.Physical.PaperReplace
