module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossOwner
import Mathlib.Tactic

/-! Each owner of the updated archive names a real mixed hull edge. -/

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



open DisjointCoreCreate Relabel
open ArchiveNames
namespace Assemble
variable {ctx : Context q} (c : Records q ctx) (ids : List ℕ) (g : Heap)
  (pre post : Bool → List SiteData) (rim : List Loc)
  {z : SiteData} {o : OwnerRec} {d : Bool} {k : Heap} {j : Job}


theorem partners (alloc : Alloc q c k ids) (old : Boundaries job.x)
    (edit : PerturbedEdit I K b p xs J G flip)
    (search : Start.Bridge.Searches job events div)
    (sub : rim ⊆ (result q c ids g pre post rim).all)
    (visible : ∀ᶠ τ in levels, rim.map (Loc.eval τ) = (painted τ J G).visible) :
    ∀ z ∈ (result q c ids g pre post rim).both, ∀ o ∈ z.owner,
      DisjointCoreCreate.Bridge.OwnerAt (result q c ids g pre post rim) z o := by
  let x := result q c ids g pre post rim
  have layout (d) : x.lane d = (job.data.lane d).map (loc (relabel q)) := rfl
  obtain ⟨τ,pr,done,ok,model⟩ := ((projected q c ids g pre post rim edit sub visible).and
    ((realized q c edit search).and ((survivor (job:=job) edit).and job.post.model.exact))).exists
  intro z mz o mo
  obtain ⟨d,m⟩ : ∃ d, z ∈ x.archive d :=
    (List.mem_append.mp mz).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  have own : z.owner ≠ none := by intro e;rw [e] at mo;contradiction
  have recorded := crossing q c ids g pre post rim alloc old m own
  rcases classification q c ids g pre post rim alloc m own with
    ⟨j,mj,i,eq⟩ | ⟨u,mu,o',e,eq⟩
  · obtain ⟨hit,edge⟩ := done _ mj
    have raw := new_crossing q c mj i
    obtain ⟨_,_,a,b⟩ := raw.owners (j.owner i) rfl
    have read (e : BoundRec) (me : e ∈ [(j.site.assign (j.owner i)).lo,
        (j.site.assign (j.owner i)).hi]) : ArchiveNames.Edge job.data e := by
      rcases List.mem_cons.mp me with rfl|me
      · exact raw.low
      rw [List.mem_singleton.mp me];exact raw.high
    obtain ⟨l,r,info⟩ := supports (z:=j.site.assign (j.owner i))
      (fun d => (model d).2.1.trans (pr.ok.legal.side_canonical d))
      (simple (x:=job.data) pr.ok (fun d => (model d).2.1)) (hit i).1
      (fun _ me _ ml => ⟨((read _ me).edge _ ml).1,((read _ me).edge _ ml).2.1⟩) a b
    exact recorded_partner pr layout z rfl eq mo recorded ⟨(hit i).2,edge⟩ info
  obtain ⟨_,_,info⟩ := retained_support mu e
  exact recorded_partner pr layout z e eq mo recorded (ok _ _ mu _ e) info

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
