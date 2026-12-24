module

public import DCH.Merger.Machine.ReplaceBridgeRenewal

/-! Exact retained space of the replacement suffix. Ray registration
allocates precisely the new nonfinite events. After reclamation,
all variation in event space is the change of event cardinality.
This identity telescopes over arbitrarily many edits. -/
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

def rayBirths (I K : Inputs) := (K.eventSet \ I.eventSet).filter fun z => z.tag≠.finite

theorem finite_births {I K t lost born flag} (delta : AddressedDelta I K t lost born flag) :
    born.length+(rayBirths I K).card=(K.eventSet \ I.eventSet).card := by
  have finite : (K.eventSet \ I.eventSet).filter (fun z => z.tag=.finite)=finiteTags K \ finiteTags I := by
    ext a
    simp only [finiteTags,Finset.mem_filter,Finset.mem_sdiff]
    tauto
  have eq : ((K.eventSet \ I.eventSet).filter (fun z => z.tag=.finite)).card=born.length := by
    rw [finite,←delta.freshLabels,List.toFinset_card_of_nodup delta.freshOnce]
    simp [labelled]
  rw [←eq]
  exact Finset.card_filter_add_card_filter_not _

theorem BridgeEntry.DispatchInput.Result.ray_allocations
    (run : arg.Result u qs now) (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (next : NextEvents I (J) addr qs now dest) :
    u.heap.keys \ s.heap.keys=(rayBirths I (J)).image dest := by
  ext j
  constructor
  · intro hit
    obtain ⟨m,off⟩ := Finset.mem_sdiff.mp hit
    obtain ⟨i,e,me,rfl⟩ := run.cover j m off
    have new_ : directed i.2 e∉I.eventSet := by
      rcases run.ray_identity ok gp ex me with ⟨old_,id⟩|⟨fresh_,_⟩
      · exact (off (id ▸ (arg.rows.events _ old_).1)).elim
      · exact fresh_
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨run.ray_current legal.result gp' ex' me,new_⟩,ray_not_finite _ _⟩,(next.ray i e me).symm⟩
  · intro hit
    obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp hit
    obtain ⟨delta,ray⟩ := Finset.mem_filter.mp ma
    obtain ⟨new_,absent⟩ := Finset.mem_sdiff.mp delta
    obtain ⟨i,e,me,rfl⟩ := ray_present legal.result gp' ex' run.current new_ ray
    rw [←next.ray i e me]
    exact Finset.mem_sdiff.mpr ⟨Retained.read_live (run.rays.stored i e me).choose_spec.2.1,
      ((run.ray_identity ok gp ex me).resolve_left (fun m => absent m.1)).2⟩

theorem BridgeEntry.DispatchInput.Result.Drained.Reindexed.Returned.balance (ret : published.Returned h)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) :
    h.keys.card+I.eventSet.card+5+(bankIds post.bank).length+born.length=s.size+(J).eventSet.card := by
  have new_ := run.ray_allocations ok legal gp gp' ex ex' published.next
  have inj : Set.InjOn dest (rayBirths I (J)) := fun _ ma _ mb =>
    published.next.unique (Finset.mem_sdiff.mp (Finset.mem_filter.mp ma).1).1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp mb).1).1
  have count := Finset.card_sdiff_add_card_eq_card (show s.heap.keys⊆u.heap.keys from fun _ => run.keys _)
  rw [new_,Finset.card_image_of_injOn inj] at count
  have seen : h.keys.card=y.size := congrArg Finset.card (ret.keys.trans published.keys)
  have lost_ := Finset.card_sdiff_add_card_inter I.eventSet (J).eventSet
  have born_ := Finset.card_sdiff_add_card_inter (J).eventSet I.eventSet
  rw [Finset.inter_comm] at born_
  have added := finite_births arg.delta
  have returned_ := done_.size
  change (rayBirths I (J)).card+s.size=u.size at count
  omega

variable {input : ent.MarkedDelta s dir addr old lost born}

theorem BridgeEntry.MarkedDelta.Returned.balance (ret : input.Returned h)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) :
    h.keys.card+I.eventSet.card+5+(bankIds post.bank).length+born.length=s.size+(J).eventSet.card := by
  obtain ⟨w,keys,_,_,returned_⟩ := ret.trace
  obtain ⟨_,_,_,_,_,_,_,_,_,report⟩ := returned_.trace
  have sz : w.size=s.size := congrArg Finset.card keys
  exact sz ▸ report.balance ok legal gp gp' ex ex'

end DCH.Merger.Physical.PaperReplace
