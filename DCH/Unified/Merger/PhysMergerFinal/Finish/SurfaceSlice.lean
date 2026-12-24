module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceLogical
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookOutside
public import DCH.Unified.Merger.PhysMergerFinal.Border.SpineSplice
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

set_option maxRecDepth 16384
namespace Block
open DisjointCoreCreate Relabel
open ArchiveNames
open Assemble
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {c : Records q} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

open Border.Sequence
variable {us vs : List SiteData} {a' : Body q c} {name : Name}

def slice (q : Routed r y events div initial final s a elapsed work)
    (us vs : List SiteData) : Slice SiteData :=
  ⟨us.map (Incident.site (relabel q)),
   (q.pass.result.fresh.map Prod.snd).map (Incident.site (relabel q)),
   vs.map (Incident.site (relabel q))⟩

theorem Surface.labels (src : Surface D k q c) : Border.Sequence.labels b q.pass.result.fresh := by
  intro z m
  have mem : z.2 ∈ PhysMergerStep.stream z.1 q.pass.result.fresh :=
    List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,by simp⟩,rfl⟩
  have weave := q.pass.result.weave.1
  refine (src.fresh q (actual b z.1) z.2 ?_).polarity
  cases e : z.1
  · rw [e,weave.2.1] at mem
    simpa [Assemble.fresh,actual,plainSide,sta] using mem
  rw [e,weave.2.2] at mem
  simpa [Assemble.fresh,actual,plainSide,revised] using mem

theorem Surface.filter (src : Surface D k q c) (d : Bool) :
    lane d (q.pass.result.fresh.map Prod.snd) = Assemble.fresh q d := by
  have left := projection src.labels false
  have right := projection src.labels true
  rw [q.pass.result.weave.1.2.1] at left
  rw [q.pass.result.weave.1.2.2] at right
  by_cases e : d = b
  · subst d
    rw [Assemble.fresh,plainSide,ite_eq_left rfl]
    exact right
  have ne : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  rw [Assemble.fresh,plainSide,ite_eq_right e,ne]
  exact left

theorem filter_map (tags : Links) (d : Bool) (rows : List SiteData) :
    lane d (rows.map (Incident.site tags)) = (lane d rows).map (Incident.site tags) := by
  induction rows with
  | nil => rfl
  | cons z zs ih =>
    simp only [Border.Sequence.lane,List.map_cons,List.filter_cons] at ih ⊢
    change (if z.polarity == d then _ else _) = _
    split <;> simp only [ih,List.map_cons]

theorem Surface.serial (src : Surface D k q c)
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs)) (d : Bool) :
    History.plain (a'.nextData (Outlook.side us) (Outlook.side vs) rim) d =
      lane d (slice q us vs).full := by
  rw [Body.nextData,Assemble.plain q c _ _ _ _ _ a'.alloc d (Outlook.outside cut d)]
  have join (l r : List SiteData) : lane d (l ++ r) = lane d l ++ lane d r :=
    List.filter_append ..
  simp only [Slice.full,slice,join,filter_map,src.filter,Assemble.stream,Indexing.refresh,
    List.map_append]
  rfl

theorem Surface.members (src : Surface D k q c)
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs)) :
    let x := a'.nextData (Outlook.side us) (Outlook.side vs) rim
    (slice q us vs).full ⊆ x.both ∧ ∀ z ∈ x.both, z.owner = none → z ∈ (slice q us vs).full := by
  intro x
  have belongs (d) : (lane d (slice q us vs).full).Perm (DisjointCoreCreate.Archive.ordinary (x.archive d)) :=
    (src.serial (a':=a') (rim:=rim) cut d) ▸ Outlook.perm_plain x d
  constructor
  · intro z m
    have mem := (belongs z.polarity).subset (List.mem_filter.mpr ⟨m,by simp⟩)
    have incl := (List.mem_filter.mp mem).1
    cases e : z.polarity <;> rw [e] at incl <;> simp [Data.both,incl]
  intro z m free
  have aux (d) (u : z ∈ x.archive d) : z ∈ (slice q us vs).full :=
    (List.mem_filter.mp ((belongs d).symm.subset (List.mem_filter.mpr ⟨u,by simp [free]⟩))).1
  exact (List.mem_append.mp m).elim (aux false) (aux true)

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
