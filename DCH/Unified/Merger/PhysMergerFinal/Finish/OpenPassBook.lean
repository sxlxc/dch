module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenExtract
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexPlain
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveReturn
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RecordPlan
import Mathlib.Tactic

/-! The old normalized sweep remains accessible before inserting side extensions. -/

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



namespace WingChain
open Block Retiring
variable {r₀ : Block.Frame (3+N)} (q : Routed r₀ y events div initial final s a elapsed work)
local notation "staRows" => q.pass.result.sta
local notation "editRows" => q.pass.result.edit
local notation "together" => q.pass.result.fresh.map Prod.snd

theorem output_read : Contains q.selected.archive q.output.heap := by
  have c := q.selected.batch.scrub.after_
  intro i r rd
  have one : (wireFrame q.selected.archive q.selected.base f).lookup i = some r :=
    TieBookWrapper.leftRead rd
  have m := Finmap.mem_of_lookup_eq_some one
  change q.selected.t.heap.lookup i = _
  rw [c.eq,Finmap.lookup_union_right (fun hit => c.boxes _ hit m),
    Finmap.lookup_union_right (fun hit => c.separate _ hit m)]
  exact one

theorem output_book (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div) :
    Book q.output.heap staRows editRows together ∧
      ((staRows ++ editRows).flatMap SiteData.ids).Nodup ∧
      ∀ i ∈ (staRows ++ editRows).flatMap SiteData.ids, i ∈ q.output.heap ∧ i ∉ job.ext := by
  obtain ⟨block,part,keys,nd,one,two⟩ := archives edit search q.geo q.pass
  rw [heap_eq] at part
  have same := same_right part q.parts
  subst block
  have valid := Indexing.plain_image edit search q.geo q.pass q.parts
  obtain ⟨l,r⟩ := archives_back edit search q.geo q.pass q.parts
  have links : TwoPhaseEngine.Links q.selected.archive together := by
    intro pre z post eq
    have hit : z ∈ together := by rw [eq];simp

    have mem := q.pass.result.weave.1.perm.mem_iff.mp hit
    obtain ⟨_,look⟩ := Finmap.mem_iff.mp (valid.keys _ (Normal.member mem _ List.mem_cons_self))
    obtain ⟨_,lk,p,d⟩ := q.pass.result.published.links pre z post eq
    exact ⟨_,look.trans (((swapSplit q.parts).read look).symm.trans lk),p,d⟩
  have book := Book.middle q.pass.result.weave.1.perm (fun z m => (valid.site z m).1)
    (prev l) (prev r) one two links
  have same (i) (mi : i ∈ (staRows ++ editRows).flatMap SiteData.ids) :
      q.output.heap.lookup i = q.selected.archive.lookup i := by
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (valid.keys _ mi)
    exact (output_read q _ _ rd).trans rd.symm
  refine ⟨book.move same,nd,?_⟩
  intro i mi
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (valid.keys _ mi)
  exact ⟨Finmap.mem_of_lookup_eq_some (output_read q _ _ rd),fun m =>
    q.selected.batch.scrub.before.blocks _ (valid.keys _ mi) (Finmap.mem_union.mpr (.inl m))⟩

end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish
