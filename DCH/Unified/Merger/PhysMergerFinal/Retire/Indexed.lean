module
public import DCH.Unified.Merger.PhysMergerFinal.Retire.Relink
import Mathlib.Tactic

/-! Retirement at a known index. Register 16 carries the queue head and
register 0 carries the selected cell on entry and its successor on exit. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Retire
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)


def atIndex (sd : Bool) (i : Fin 24) : Machine :=
  .seq (port 27) (program sd) ((relink i.val).toRoutine (port 27))

structure Indexed (s t : State) (pre : List SiteData) (z : SiteData) (post : List SiteData) :
    Prop where
  effects : ∃ g, Deletes s.heap g z.ids ∧ Relink g t.heap pre (front (post.map SiteData.addr))
  work : Worklist t.heap (pre ++ post)
  unique : ((pre ++ post).flatMap SiteData.ids).Nodup
  head : bankRegs t 16 = front ((pre ++ post).map SiteData.addr)
  next : bankRegs t 0 = front (post.map SiteData.addr)
  saved_other : ∀ j ≠ laneReg 0, j ≠ laneReg 16 → saved t j = saved s j

variable {s t : State} {pre post : List SiteData} {x : Data} {sd : Bool}
  {z : SiteData} {l r : Word} {i : Fin 24}

private theorem suffix {h : Heap} (work : Worklist h (pre ++ z :: post)) :
    Worklist h (z :: post) := by
  induction pre with
  | nil => exact work
  | cons _ _ ih => exact ih work.2

theorem atIndex_runs (cur : bankRegs s 0 = .ptr z.addr)
    (head : bankRegs s 16 = front ((pre ++ z::post).map SiteData.addr))
    (src : StampedPayload x sd s.heap z l r)
    (work : Worklist s.heap (pre ++ z::post))
    (nd : ((pre ++ z::post).flatMap SiteData.ids).Nodup) (index : pre.length = i.val) :
    ∃ t, (atIndex sd i).Runs s t (rate * (1+z.inner.length)+48) s.size ∧
      Hardware.Audited (atIndex sd i) s t (rate * (1+z.inner.length)+48) s.size ∧
      Indexed s t pre z post := by
  have split := List.nodup_append.mp (List.flatMap_append ▸ nd :
    (pre.flatMap SiteData.ids ++ (z::post).flatMap SiteData.ids).Nodup)
  obtain ⟨u,run,_,out⟩ := program_runs cur src (suffix work) split.2.1
  obtain ⟨t,step,link,rows,first,keep⟩ :=
    relink_runs ((out.keep 16 (by decide)).trans head) out.head work nd out.deleted out.work
  rw [index] at step
  have go : (atIndex sd i).Runs s t (rate * (1+z.inner.length)+48) s.size :=
    (Routine.seq_runs (port 27) run step).mono (by omega) (max_le le_rfl run.output_size)
  have unique : ((pre ++ post).flatMap SiteData.ids).Nodup := by
    rw [List.flatMap_append]
    rw [List.flatMap_cons] at split
    refine List.nodup_append.mpr ⟨split.1,(List.nodup_append.mp split.2.1).2.1,?_⟩
    exact fun _ m _ q => split.2.2 _ m _ (List.mem_append_right _ q)
  exact ⟨t,go,Hardware.audited go,⟨_,out.deleted,link⟩,rows,unique,first,
    (keep _ (by decide : laneReg 0 ≠ laneReg 16)).trans out.head,
    fun j m n => (keep j n).trans (out.saved_other j m)⟩

namespace Indexed

variable (a : Indexed s t pre z post)
include a

theorem keep (j : Fin 32) (first : j ≠ 0) (second : j ≠ 16) : bankRegs t j = bankRegs s j :=
  a.saved_other _ (fun e => first (Fin.ext (congrArg (@Fin.val R_core) e)))
    (fun e => second (Fin.ext (congrArg (@Fin.val R_core) e)))

theorem away {j : ℕ} (off : j ∉ z.ids) (prev : ∀ v ∈ pre, j ≠ v.addr) :
    t.heap.lookup j = s.heap.lookup j := by
  obtain ⟨g,del,link⟩ := a.effects
  exact (link.away prev).trans (del.away _ off)

theorem live {j : ℕ} (m : j ∈ z.ids) : j ∈ s.heap := by
  obtain ⟨_,del,_⟩ := a.effects
  exact del.live _ m

theorem gone {j : ℕ} (m : j ∈ z.ids) : j ∉ t.heap := by
  obtain ⟨_,del,link⟩ := a.effects
  rw [←Finmap.mem_keys,link.domain,Finmap.mem_keys]
  exact del.gone _ m

theorem keys : t.heap.keys = s.heap.keys \ z.ids.toFinset := by
  obtain ⟨g,del,link⟩ := a.effects
  rw [link.domain]
  ext j
  rw [Finset.mem_sdiff,List.mem_toFinset,Finmap.mem_keys,Finmap.mem_keys]
  by_cases m : j ∈ z.ids
  · simp [m,del.gone _ m]
  simp [m,del.outside m]

theorem released {k : ℕ} (go : (atIndex sd i).Runs s t k s.size) :
    let P := atIndex sd i
    ∃ last, P.code last = .halt ∧ ∃ call : P.machine.Call (P.state P.first s) (P.state last t),
      call.time ≤ k ∧ call.space ≤ s.size ∧
      ∀ j ∈ z.ids, ∃ u ∈ call.states, Hardware.Releases u j := by
  obtain ⟨last,halt,call,time,space,release⟩ := Hardware.audited go
  exact ⟨last,halt,call,time,space,fun j m => release j (.inl (a.live m)) (a.gone m)⟩

end Indexed

end DCH.Unified.Merger.PhysMergerFinal.Start.Retire
