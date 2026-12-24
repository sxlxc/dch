module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationReplay
import Mathlib.Tactic

/-! Reconnecting the ordered publication stream preserves both directions of the spine and all crossing events. -/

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

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {c : Block.Records q}

open ArchivePath (Walk)
open BackPrep (FreshSites siteLinkHeap)
open PhysMergerStep (stream)
private theorem back_walk {g : Heap} {zs ys : List SiteData}
    (path : TwoPhaseEngine.Links g (zs.reverse ++ ys)) :
    Walk g 7 (zs.map SiteData.addr) := by
  induction zs generalizing ys with
  | nil => trivial
  | cons z zs ih =>
    have step : (z :: zs).reverse ++ ys = zs.reverse ++ z :: ys := by simp
    obtain ⟨row,rd,prev,_⟩ := path zs.reverse z ys step
    refine ⟨⟨row,rd,?_⟩,ih (ys:=z::ys) (step ▸ path)⟩
    rwa [front,List.head?_map,←List.getLast?_reverse]

private theorem relink_path {l : DisjointCoreBack.Segment} (s : FreshSites l)
    {g : Heap} (i : ℕ) (j : Fin 10) (hj : j = 7 ∨ j = 8) :
    Fields g (s.link g) i (fun k => k = j) := by
  rw [FreshSites.link,BackPrep.linkHeap]
  split
  · exact .of_eq rfl
  intro row lk
  obtain ⟨q,rd,same⟩ := SpineFront.read_update lk s.plain.getLast? 1 (front s.crossing)
  obtain ⟨r,get,eq⟩ := SpineFront.read_update rd s.crossing.head? 0 (optPtr s.plain.getLast?)
  refine ⟨_,get,?_⟩
  rintro _ rfl
  rcases hj with rfl|rfl <;> simp [eq,same]

theorem Records.member (c : Records q) {z : SiteData}
    (m : z ∈ q.pass.result.fresh.map Prod.snd) :
    z ∈ sta q ++ revised q ∧ z ∈ c.plan.west.fresh ++ c.plan.east.fresh ∧
      z.addr ∈ q.selected.archive := by
  obtain ⟨⟨d,z⟩,md,rfl⟩ := List.mem_map.mp m
  have weave := q.pass.result.weave.1
  have included : z ∈ stream d q.pass.result.fresh :=
    List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨md,by simp⟩,rfl⟩
  have live : z ∈ sta q ++ revised q := by
    cases d
    · exact List.mem_append_left _ (by rw [weave.2.1] at included;exact included)
    exact List.mem_append_right _ (by rw [weave.2.2] at included;exact included)
  have sides : z ∈ plainSide b false (sta q) (revised q) ∨
      z ∈ plainSide b true (sta q) (revised q) := by
    cases b <;> simp only [plainSide,↓reduceIte,Bool.false_eq_true]
    · exact (List.mem_append.mp live).symm
    exact List.mem_append.mp live
  refine ⟨live,?_⟩
  rcases sides with m|m
  · exact ⟨List.mem_append_left _ (List.mem_append_left _ m),
      c.wl.live _ (by rw [c.wl.plain];exact List.mem_map_of_mem m)⟩
  exact ⟨List.mem_append_right _ (List.mem_append_left _ m),
    c.er.live _ (by rw [c.er.plain];exact List.mem_map_of_mem m)⟩

theorem Records.order (c : Records q) (actual : Built job)
    (edit : PerturbedEdit I K b p xs J G flip) :
    Extract.line c.plan.frame (feeds q.pass 2) ∧
    feeds q.pass 2 ⊆ (c.plan.west.fresh ++ c.plan.east.fresh).map SiteData.addr ∧
    ∀ᶠ t in levels, ScheduleAt c.plan.events t (painted t I K) (painted t J G) := by
  have links : TwoPhaseEngine.Links c.plan.frame (q.pass.result.fresh.map Prod.snd) := by
    intro pre z post eq
    have m := (Records.member (q:=q) c (z:=z) (by rw [eq];simp)).2.2
    obtain ⟨row,lk,lo,hi⟩ := q.pass.result.published.links _ _ _ eq
    obtain ⟨orig,rd⟩ := Finmap.mem_iff.mp m
    obtain rfl := Option.some.inj (((swapSplit q.parts).read rd).symm.trans lk)
    have batch := q.selected.batch
    have inv := batch.after_.inventory
    have original : q.selected.wire.heap.lookup z.addr = some _ := (swapSplit inv.split).read
      (TieBookWrapper.rightRead inv.disjoint ((swapSplit batch.after_.eventFrame).read
        (TieBookWrapper.leftRead rd)))
    have middle := (batch.rows actual edit c.inputs (aux_in (.inl m))).trans original
    have field {j : Fin 10} (hj : j = 7 ∨ j = 8) :
        ∃ final, c.plan.frame.lookup z.addr = some final ∧ final j = orig j := by
      obtain ⟨_,before,left⟩ := relink_path c.west _ _ hj _ middle
      obtain ⟨_,after,right⟩ := relink_path c.east _ _ hj _ before
      exact ⟨_,after,(right _ rfl).trans (left _ rfl)⟩
    obtain ⟨_,low,left⟩ := field (.inl rfl)
    obtain ⟨_,high,right⟩ := field (.inr rfl)
    cases Option.some.inj (low.symm.trans high)
    exact ⟨_,low,left.trans lo,right.trans hi⟩
  refine ⟨⟨spine_walk (pre:=[]) links,?_⟩,?_,?_⟩
  · change ArchivePath.Walk _ _ ((q.pass.result.fresh.map Prod.snd).map SiteData.addr).reverse
    rw [←List.map_reverse]
    exact back_walk (ys:=[]) (by simpa)
  · intro i mi
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mi
    exact List.mem_map_of_mem (Records.member (q:=q) c mz).2.1
  filter_upwards [q.geo] with t geo
  exact geo.schedule.1

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
