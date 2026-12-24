module

public import DCH.Merger.Machine.ReplaceKeepEvents

/-! Every returned finite event is ready for the next call. The queue
handles changed partners. The saved frame and the geometric delta
suffice for events that no search visited. -/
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

theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.Returned.unchanged
    (ret : published.Returned h) (ok : I.Legal) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (layout : RetirementLayout post prior room)
    (prior_ : arg.PriorFields) {x} (mx : x∈(J).eventSet) (tag : x.tag=.finite)
    (m₀ : x∈I.eventSet) (quiet : x∉requests I (J) p) (f) (mf : f∈[0,2,3,7]) :
    read h (dest x) f=read s.heap (addr x) f := by
  have kept := published.event_kept ok legal gp gp' ex ex' layout x mx
  have safe : (∀q∈qs,dest x≠q.id) ∧ (∀b,∀e∈now b,dest x≠e.addr) := by
    constructor
    · intro q mq hit
      have req := run.queue.issued q mq
      have eq := published.next.unique mx (requested_current req) (hit.trans (published.next.finite q mq))
      exact quiet (eq.symm ▸ req)
    · intro i e me hit
      have cur := (issued_iff legal.result gp' ex' i.2 e).mpr
        ⟨i.1,(run.current i).symm.trans (by rw [show now i=some e from me];rfl)⟩
      have eq := published.next.unique mx cur (hit.trans (published.next.ray i e me))
      exact ray_not_finite i.2 e ((congrArg Tagged.tag eq).symm.trans tag)
  rw [ret.copy_before legal gone gp' ex' kept f (.inl safe),published.next.common x m₀ mx]
  have fields : f∉[5,6] ∧ f≠4 ∧ f≠5 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mf
    rcases mf with rfl|rfl|rfl|rfl <;> decide
  apply run.frame _ (arg.rows.events x m₀).1 _ (.inl (prior_.private_ x m₀)) (.inl ?_)
    (.inr fields.1) (.inr fields.2.1) (.inr fields.2.2)
  intro g z mz hit
  have eq := arg.support.unique m₀ (Finset.mem_filter.mp (Finset.mem_inter.mp mz).1).1 hit
  have sched : z∈(requests I (J) p).filter (fun e => e.tag=.finite) :=
    finite_schedule.mpr (.inr (by cases g; exact .inl mz; exact .inr mz))
  exact quiet (eq.symm ▸ (Finset.mem_filter.mp sched).1)

theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.Returned.finite
    (ret : published.Returned h) (ok : I.Legal) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (layout : RetirementLayout post prior room)
    (prior_ : arg.PriorFields) (x) (mx : x∈(J).eventSet) (tag : x.tag=.finite) :
    Column h (dest x,x.point.1) ∧
    NativePartners.Linked h post.loc (J).left.toFinset (J).right.toFinset false (dest x) x := by
  by_cases req : x∈requests I (J) p
  · obtain ⟨q,mq,rfl⟩ := run.queue.complete x req tag
    have kept := published.event_kept ok legal gp gp' ex ex' layout q.tagged mx
    rw [←published.next.finite q mq] at kept ⊢
    obtain ⟨b,pos,num,den⟩ := done_.columns legal.result gp' ex' layout q mq
    exact ⟨⟨b,pos,(ret.copy_private legal gone kept 0).trans num,(ret.copy_private legal gone kept 7).trans den⟩,
      transfer_linked (done_.partners legal.result gp' ex' layout q mq) (fun f _ => ret.copy_private legal gone kept f)⟩
  have m₀ : x∈I.eventSet := by
    by_contra ne
    exact req (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨mx,ne⟩))
  have copy := ret.unchanged ok legal gone gp gp' ex ex' layout prior_ mx tag m₀ req
  obtain ⟨⟨b,pos,num,den⟩,old_⟩ := prior_.finite x m₀ tag
  have present := still_linked ok legal gp gp' ex ex' mx req old_
  obtain ⟨a,c,edge,mix,span,left,right⟩ := present
  exact ⟨⟨b,pos,(copy 0 (by decide)).trans num,(copy 7 (by decide)).trans den⟩,a,c,edge,mix,span,
    (copy 2 (by decide)).trans left,(copy 3 (by decide)).trans right⟩

end DCH.Merger.Physical.PaperReplace
