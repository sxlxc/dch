module

public import DCH.Merger.Machine.ReplaceRayRenewal
public import DCH.Merger.Machine.ReplaceRoomRenewal

/-! The event archive needed at the start of Replace is present again
on the returned heap. The new address function only names existing
records. No traversal of the old or new event set is performed. -/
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

private theorem partner_names {I : Inputs} {loc loc' h rev id a}
    (pair : NativePartners.Linked h loc I.left.toFinset I.right.toFinset rev id a)
    (agree : ∀q∈I.points,loc' q=loc q) :
    NativePartners.Linked h loc' I.left.toFinset I.right.toFinset rev id a := by
  obtain ⟨x,y,adj,mix,span,words⟩ := pair
  refine ⟨x,y,adj,mix,span,?_⟩
  rw [agree x (upperVertices_subset _ adj.1),agree y (upperVertices_subset _ adj.2.1)]
  exact words

theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.Returned.archive
    (ret : published.Returned h) (ok : I.Legal) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (layout : RetirementLayout post prior room)
    (prior_ : arg.PriorFields) {regs : Fin 10→Word} {es' : List Item}
    (table : SharedHandle.Creation.Ready ⟨regs,h⟩ (J) root l r (post.chain false) (post.chain true) es')
    (agree : ∀q∈(post.chain false++post.chain true).map Cell.point,locate es' q=post.loc q) :
    EventArchive h (J) root dir (fun g => cells g (post.chain false) (post.chain true)) (locate es') room dest now
      (footprint root l r (post.chain false) (post.chain true) es') := by
  have names (q) (mq : q∈(J).points) := agree q (post.coord_of_point mq)
  have off {j} (k : run.Kept j) : j∉footprint root l r (post.chain false) (post.chain true) es' :=
    fun m => k.public_ (.inl (footprint_in_active table agree m))
  have saved := run.directory_kept prior_ layout
  have lookup := ret.directory_fields legal gone gp' ex' prior_ layout
  have event := published.event_kept ok legal gp gp' ex ex' layout
  have ray := ret.ray_kept ok legal gp gp' ex ex' layout
  have finite := ret.finite ok legal gone gp gp' ex ex' layout prior_
  refine ⟨⟨published.next.unique,ret.index,?_,fun a ma tag => (finite a ma tag).1,
    fun a ma tag => partner_names (finite a ma tag).2 names, fun a ma _ => off (event a ma),
    fun a ma _ q _ f => (event a ma).slots q f⟩,ret.master legal gone prior_,?_,
    fun i => (lookup _).trans (run.rays.table i),?_,run.current,published.next.ray,
    fun i e me => partner_names (ret.ray_partner ok legal gone gp gp' ex ex' layout i e me) names,
    off saved,fun q _ f => saved.slots q f, fun i e me => off (ray i e me),
    fun i e me q _ f => (ray i e me).slots q f⟩
  · intro a ma b mb eq
    exact (ent.unique a (post.coord_of_point ma) b (post.coord_of_point mb) false false eq).1
  · have same : (fun g => cells g (post.chain false) (post.chain true))=post.chain := by funext g; cases g <;> rfl
    rw [same]
    exact fun i => (lookup _).trans (run.rays.cache i)
  · intro i e me
    obtain ⟨b,pos,num,sec,den⟩ := run.rays.stored i e me
    have copy := ret.copy_before legal gone gp' ex' (ray i e me)
    exact ⟨b,pos,(copy 0 (.inr (by decide))).trans num,(copy 1 (.inr (by decide))).trans sec,
      (copy 7 (.inr (by decide))).trans den⟩

end DCH.Merger.Physical.PaperReplace
