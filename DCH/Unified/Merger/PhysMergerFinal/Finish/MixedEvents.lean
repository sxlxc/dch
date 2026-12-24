module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MixedFlag
import Mathlib.Tactic

/-! An emitted divider identifies a unique crossing. New equalities are all emitted. -/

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


open SpineCore.Init SpineCore.Init.Cross
open Reverse (EventAt)
open Contact (firstNode lastNode)
open Ticket (Trace Stamped Mark)
open Set
variable {item : Event} {pt : Mark job τ} {ms : List (Mark job τ)}
  {east : Bool} {e : EventAt job τ}

open Overlay
open Codec.Source (Label)
variable {A B : Inputs} {u₁ v₁ a₁ : Point} {i n : ℕ}

variable {bs : List (SiteBand (Launch.oldInner job τ) (Launch.edited job τ) (Launch.family job τ))}
  {x₁ x₂ : ℝ} {m : Mark job τ} {it : Event} {ii : CrossingWire.Item}
open Launch (oldInner edited oldOuter family)

open Emit

theorem emitted_columns (occ : Emit.Occurrences events τ A B) :
    ((emitted events).map fun it => it.query.z.evalX τ).Nodup ∧
    ∀ z ∈ B.equalities \ A.equalities, ∃ e ∈ emitted events, e.query.z.evalX τ = z.1 := by
  obtain ⟨f,moved,l,r,geo,rev,coh,all,_⟩ := occ.rows
  obtain ⟨ord,eq⟩ := order_collect (ys:=[]) f rev (by simp) (by simp) (by simpa using coh)
  rw [List.append_nil] at eq
  have loc (e) (m : e ∈ emitted events) : (label f e).1 = e.query.z.evalX τ := by
    obtain ⟨b,h,k,q,_⟩ := Emit.origin m
    rw [List.append_nil] at h
    unfold label
    rw [← k,← q]
    exact (geo b h).1
  refine ⟨?_,?_⟩
  · rw [←List.map_congr_left loc]
    exact List.pairwise_map.mpr ((List.pairwise_map.mp ord).imp fun h => h.ne)
  intro z m
  have mem : z ∈ ((events.map (label f)).toFinset : Set Point) := by rw [all]; exact .inl m
  rw [←eq] at mem
  obtain ⟨e,n,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  exact ⟨e,n,(loc _ n).symm⟩

theorem source_trace {x : Data} {ps : List CrossingWire.Item} {js : List Job}
    (order : CrossingWire.ItemJobs x ps js) (τ : Params) :
    js.map (fun j => j.a.eval τ) = ps.map (fun i => i.edges.source.eval τ) := by
  induction order with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

theorem events_complete (pass : Passage first s y events div initial final work)
    (triples : NoThreeCollinear (oldOuter job τ ∪ edited job τ : Finset Point))
    (pad : TieBookWrapper.Padded J (painted τ J G)) :
    (c.plan.jobs.map (fun j => j.a.eval τ)).Nodup ∧
    ∀ z ∈ (painted τ J G).equalities \ (painted τ I K).equalities,
      ∃ j ∈ c.plan.jobs, Flag (painted τ J G) (j.a.eval τ) z.1 := by
  have tk := pass.taken.shelf
  have occ := tk.decoded_occurrences first.ordered triples
  have originals := ctx.batch.after_.originals.1
  have flag (i) (mem : i ∈ ctx.items) :
      Flag (painted τ J G) (i.edges.source.eval τ) (i.event.query.z.evalX τ) := by
    have emitted : i.event ∈ emitted events := by rw [←originals]; exact List.mem_map_of_mem mem
    obtain ⟨⟨d,e⟩,m,stamp⟩ := tk.collected_at emitted
    obtain ⟨ask,found,wire,_⟩ := (ctx.batch.marks i mem).identify stamp
    obtain ⟨j,_,l,r⟩ := ordered_job ctx.batch.order i mem
    have issue : Issued job τ j (d,e) :=
      ⟨ask,found,l.trans (by rw [wire];rfl),r.trans (by rw [wire];rfl)⟩
    rw [←l,←stamped_column stamp]
    exact issue_column (Reverse.history first).repaired issue m
  have src :
      c.plan.jobs.map (fun j => j.a.eval τ) =
      ctx.items.map (fun it => it.edges.source.eval τ) := by
    rw [←source_trace ctx.batch.order τ]
    change ((List.map (rebind c.plan.frame) _).map _) = _
    rw [List.map_map];rfl
  obtain ⟨nd,cover⟩ := emitted_columns occ
  rw [←originals,List.map_map] at nd
  constructor
  · rw [src]
    apply nd.of_map.map_on
    intro i n j m eq
    apply List.inj_on_of_nodup_map nd n m
    exact (flag _ n).single (eq.symm ▸ flag _ m) pad.apart
  intro z m
  obtain ⟨e,n,eq⟩ := cover z m
  rw [←originals] at n
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp n
  obtain ⟨j,mj,l⟩ := List.mem_map.mp (show i.edges.source.eval τ ∈ c.plan.jobs.map (fun j => j.a.eval τ)
    by rw [src];exact List.mem_map_of_mem mi)
  exact ⟨j,mj,by rw [l,←eq];exact flag _ mi⟩

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
