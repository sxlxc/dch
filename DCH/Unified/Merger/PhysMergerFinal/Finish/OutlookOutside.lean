module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookStream
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PortRecovery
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

open SpineFront ArchivePath TaggedLane Extract Crossing
open DisjointCoreCreate hiding addresses ids
namespace Outlook

def side (xs : List SiteData) (d : Bool) := xs.filter (fun z => z.polarity == d)

theorem without {us ms vs : List SiteData} (nd : ((us ++ (ms ++ vs)).map SiteData.addr).Nodup) :
    (us ++ (ms ++ vs)).filter (fun z => decide (z.addr ∉ ms.map SiteData.addr)) = us ++ vs := by
  rw [List.map_append,List.map_append] at nd
  obtain ⟨_,rest,one⟩ := List.nodup_append.mp nd
  have two := (List.nodup_append.mp rest).2.2
  rw [List.filter_append,List.filter_append,(List.filter_eq_self (l:=us)).mpr,
    (List.filter_eq_nil_iff (l:=ms)).mpr,(List.filter_eq_self (l:=vs)).mpr,List.nil_append]
  · intro z m
    exact decide_eq_true fun n => two _ n _ (List.mem_map_of_mem m) rfl
  · intro z m
    simp [List.mem_map_of_mem (f:=SiteData.addr) m]
  intro z m
  exact decide_eq_true fun n => one _ (List.mem_map_of_mem m) _ (List.mem_append_left _ n) rfl

theorem outside {us vs : List SiteData}
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs)) (d : Bool) :
    (side us d ++ side vs d).Perm (Archive.ordinary (job.data.archive d)) := by
  obtain ⟨_,_,_,_,live,ov,_⟩ := job.post.indices
  have nd := SpineBack.unique live.origin.choose_spec.1
  rw [addresses,cut] at nd
  let keep := fun z : SiteData => decide (z.addr ∉ ids job.rows)
  have same : side us d ++ side vs d = (History.plain job.x d).filter keep := by
    rw [←ov.streams,cut,List.filter_filter]
    conv_rhs =>
      arg 1
      ext z
      exact Bool.and_comm ..
    rw [← List.filter_filter]
    change _ = side ((us ++ (job.rows.map Prod.snd ++ vs)).filter
      (fun z => decide (z.addr ∉ (job.rows.map Prod.snd).map SiteData.addr))) d
    rw [without nd,side,side,side,List.filter_append]
  rw [same]
  apply ((perm_plain job.x d).filter keep).trans
  apply List.Perm.of_eq
  rw [Archive.ordinary,Archive.ordinary,job.post.archive,outerSites,List.filter_filter,List.filter_filter]
  apply List.filter_congr
  intro z mz
  cases free : z.owner with
  | some => simp
  | none =>
    have off : z.addr ∉ Crossing.selected job.x job.lo job.a.pivot job.hi := by
      intro n
      obtain ⟨w,mw,o,own,_,e⟩ := ownerSites_iff.mp n
      have distinct := ArchivePath.unique live.graph
      rw [both_eq] at distinct
      obtain rfl := List.inj_on_of_nodup_map distinct
        (show z ∈ job.x.both by cases d <;> simp [Data.both,mz]) mw e
      change z.owner = some o at own
      rw [free] at own
      contradiction
    simp [keep,Sweep.Want,off]

end Outlook

end DCH.Unified.Merger.PhysMergerFinal.Finish
