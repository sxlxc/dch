module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OldHeaders
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}


namespace Indexing
open SpineFront ArchivePath CutList Extract
variable {x : Data} {z : SiteData} {k g base : Heap} {tab : IncidentTable} {l r xs' : List ℕ}

open SpineFront.Crossing
theorem Reads.kept (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    {d : Bool} (mz : z ∈ job.data.archive d) : Reads job.ext z := by
  obtain ⟨_,_,act,_⟩ := actual
  obtain ⟨_,_,_,_,_,_,guard,snap,bl,wash,log,_,_,_,live,ov,_⟩ := act.trace
  obtain ⟨_,before,post,change⟩ := guard.slab
  obtain ⟨_,unlink,div⟩ := post.detached
  obtain ⟨_,tr,er⟩ := log.trace
  rw [job.post.archive] at mz
  obtain ⟨m,keep⟩ := List.mem_filter.mp mz
  have off := of_decide_eq_true keep
  have safe (o) (own : o ∈ z.owner) (mo : o ∈ damageOwners job.x job.lo job.a.pivot job.hi) :
      False := off (.inl (ownerSites_iff.mpr ⟨_,both_mem m,_,own,mo,rfl⟩))
  have rest : z ∈ remainder job.x (job.rows.map Prod.snd) :=
    List.mem_filter.mpr ⟨both_mem m,decide_eq_true (fun hit => off (.inr hit))⟩
  have nd := SpineBack.unique live.origin.choose_spec.1
  rw [post.interval] at nd
  have unique := (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2).2.1
  have perm := SpineFront.partition live.graph (fun _ n => (post.plain _ n).1)
    (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
  rw [(perm.flatMap_right _).nodup_iff,List.flatMap_append] at unique
  have key : z.addr ∈ z.ids := List.mem_cons_self
  have hit : z.addr ∈ job.x.both.flatMap SiteData.ids :=
    List.mem_flatMap.mpr ⟨_,both_mem m,key⟩
  have ne : z.addr ≠ root := fun e =>
    (List.nodup_cons.mp live.graph.unique).1 (List.mem_append_right _ (e ▸ hit))
  obtain ⟨head,tail,a₀,b₀,rd⟩ := Reads.unlinked live ov (both_mem m) unlink
  have away := div.away z.addr (fun n => (List.nodup_append.mp unique).2.2
    _ (List.mem_flatMap.mpr ⟨_,rest,key⟩) _ n rfl)
  obtain ⟨_,lk,_,_,same⟩ := post.carry change edit (.inr hit) (away.trans rd)
  have kept := Reads.trail (z:=z) (h:=_) (by
    refine ⟨head,tail,a₀,b₀,?_⟩
    rw [wash _ (Sweep.noIndex live (.tail _ (List.mem_append_right _ hit))),
      bl.same (fun _ eff => (writes_off live (reaches live.graph eff)).1.2 hit),lk,same ne]) tr
  obtain ⟨_,_,_,_,read⟩ := kept
  exact ⟨_,_,_,_,(er.other _ (snap.untouched live.graph (both_mem m) safe key)).trans
    ((Finmap.lookup_insert_of_ne _ ne).trans read)⟩

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
