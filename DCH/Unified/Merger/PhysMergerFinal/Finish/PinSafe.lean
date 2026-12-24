module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinPlan
import Mathlib.Tactic

/-! Every surviving cache still agrees with its old pin outside the changed rows. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open SpineCore.Init TwoPhaseEngine Overlay Historical PhysMergerStep Set
namespace PinCourse
variable {d : Bool} {z : SiteData} {τ : Params}

open DisjointCoreCreate
open Excursion (tags)
variable {x : Data} {base : Heap} {ls rs : Tip.Register} {i : ℕ}
  {l r : List Loc} {A B : Inputs} {c k : Columns} {pre post : List SiteData}
  {w : SpineBack.Window}
local notation "relabel" => Relabel.loc (Excursion.tags ls rs)
local notation "reuse" => Incident.site (Excursion.tags ls rs)


structure Passage (job : Work root I J K G u b flip p xs h f src out)
    (x : Data) (w : SpineBack.Window) (ls rs : Tip.Register) (pre post : List SiteData)
    (l r : List Loc) (τ : Params) (c : Columns) : Prop where
  ret : Retained job x w ls rs pre post
  st : Stable job (Relabel.loc (Excursion.tags ls rs)) l r
  interval : Interval x w
  prev : Cross.Model τ (painted τ I K) I job.x c
  next : Cross.Model τ (painted τ J G) J x (Axis.columns τ (painted τ J G) x)
  marg : Exterior job τ c pre post
  preserved : ∀ z ∈ pre ++ post,
    (Axis.columns τ (painted τ J G) x).lo (Incident.site (Excursion.tags ls rs) z) = c.lo z ∧
    (Axis.columns τ (painted τ J G) x).hi (Incident.site (Excursion.tags ls rs) z) = c.hi z
  exact : ∀ d v, v ∈ w.clipped d ↔ v ∈ course x d ∧ ∃ y ∈ w.sites.mid,
    Selective.Located τ (Axis.columns τ (painted τ J G) x) v y

namespace Passage
variable (a : Passage job x w ls rs pre post l r τ c)
include a

theorem safe (graph : Graph x i base) : Block.Body.SafeColumns job x w τ c := by
  intro v mv _ z mz _ cache en y my skip pos side
  have ext : y ∈ pre ++ post := by simp [a.ret.cut,skip] at my;simp;tauto
  obtain ⟨_,_,_,live,_⟩ := (before job).physical
  obtain ⟨d,md⟩ : ∃ d, z ∈ job.x.lane d := by
    rcases List.mem_append.mp mz with m|m
    · exact ⟨false,m⟩
    exact ⟨true,m⟩
  have pol : y.polarity = !d := by
    rw [DisjointCoreFront.lane_side live.graph md] at side
    cases d <;> simpa using Ne.symm side
  obtain ⟨P⟩ := pair a.prev d
  have inside := strict_inside a.prev P md my pol pos
  have away : ExteriorPoint job τ d z := by
    rintro rfl
    exact (a.marg y ext pol _ inside).imp And.right And.right
  obtain ⟨_,mem,_,pass,_⟩ := a.st.access graph a.ret.lanes (Selective.increasing a.prev b)
    (Selective.increasing a.next b) (.inl md) away
  have new : relabel z ∈ x.lane d := by rw [a.ret.lanes];exact List.mem_map_of_mem mem
  have nd := graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have same : relabel z = v := List.inj_on_of_nodup_map nd.2.1.1.1.2.1 (inAll new) mv cache
  rw [←same]
  refine ⟨pass en,reuse y,a.ret.now a.interval ext,rfl,?_,side⟩
  obtain ⟨le,ri⟩ := a.preserved y ext
  rw [le,ri]
  exact pos

end Passage

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish
