module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossFresh
import Mathlib.Tactic

/-! A surviving exterior bridge ticket is wired into a fresh job with the original source vertices. -/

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


theorem ordered_job {x : Data} {ps : List CrossingWire.Item} {js : List Job}
    (order : CrossingWire.ItemJobs x ps js) (it : CrossingWire.Item) (m : it ∈ ps) :
    ∃ j ∈ js, j.a = it.edges.source ∧ j.b = it.edges.target := by
  induction order with
  | nil => contradiction
  | cons spec _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨_,List.mem_cons_self,rfl,rfl⟩
    obtain ⟨j,m,eq⟩ := ih m
    exact ⟨j,.tail _ m,eq⟩

theorem serves (inc : Ticket.Incident job d o) :
    ∃ j ∈ c.plan.jobs, j.a = o.leftSrc ∧ j.b = o.rightSrc := by
  obtain ⟨τ,first,pass,_⟩ := q.selected.passages.exists
  obtain ⟨ev,m,left,right⟩ := pass.taken.serves d o inc
  have tk := pass.taken.shelf
  have sep (i) (m : i ∈ events) : i.row 2 = .ptr i.query.sep := by
    obtain ⟨_,_,_,_,row,_⟩ := Ticket.Output.stamp tk m
    rw [row];rfl
  have keys := (Ticket.collected_queue tk.log.unique tk.separate sep).1
  have seen : ev.query.sep ∈ dividers (emitted events) := by
    rw [emitted,keys,List.mem_reverse];exact List.mem_map_of_mem m
  obtain ⟨e,mem,eq⟩ := List.mem_map.mp seen
  obtain ⟨e',old,ys,rfl⟩ := Ticket.from_collect mem
  have same : e' = ev := List.inj_on_of_nodup_map tk.separate old m eq
  subst e'
  rw [←ctx.batch.after_.originals.1] at mem
  obtain ⟨it,mi,evEq⟩ := List.mem_map.mp mem
  obtain ⟨s,t,l,r⟩ := (ctx.batch.marks it mi).ends
  rw [evEq] at l r
  obtain ⟨u,v,_,pairs⟩ := inc.pairs
  have lmem : o.leftSrc ∈ job.data.all := by
    apply Indexing.in_all (d:=o.left.side)
    obtain ⟨pre,post,eq⟩ := pairs.left
    rw [eq];exact List.mem_append_right _ List.mem_cons_self
  have rmem : o.rightSrc ∈ job.data.all := by
    apply Indexing.in_all (d:=!o.left.side)
    obtain ⟨pre,post,eq⟩ := pairs.right
    rw [eq];exact List.mem_append_right _ (.tail _ List.mem_cons_self)
  obtain ⟨j,m,a,b⟩ := ordered_job ctx.batch.order it mi
  exact ⟨_,List.mem_map_of_mem (f:=rebind c.plan.frame) m,
    a.trans (Ticket.same_node job.post.lanes job.post.tagged s lmem
      (Word.ptr.inj (l.symm.trans left))),
    b.trans (Ticket.same_node job.post.lanes job.post.tagged t rmem
      (Word.ptr.inj (r.symm.trans right)))⟩

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
