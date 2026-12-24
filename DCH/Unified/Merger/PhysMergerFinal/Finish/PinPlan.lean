module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinPool
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinReused
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentSite
import Mathlib.Tactic

/-! Describe the untouched site rows and their columns. Relabeling preserves the underlying addresses. -/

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

structure Retained (job : Work root I J K G u b flip p xs h f src out)
    (x : Data) (w : SpineBack.Window) (ls rs : Tip.Register) (pre post : List SiteData) : Prop where
  cut : spine job.x = pre ++ (job.rows.map Prod.snd ++ post)
  left : w.sites.pre = pre.map (Incident.site (Excursion.tags ls rs))
  right : w.sites.post = post.map (Incident.site (Excursion.tags ls rs))
  lanes : ∀ d, x.lane d = (job.data.lane d).map (Relabel.loc (Excursion.tags ls rs))

theorem distinct (ord : Ordered x c) : (spine x).Nodup := by
  exact ord.sorted.imp_of_mem fun ma _ le eq => by
    subst_vars
    exact (ord.width _ ma).not_ge le

theorem Retained.was (st : Retained job x w ls rs pre post) (mz : z ∈ pre ++ post) :
    z ∈ spine job.x := by simp [st.cut];simp at mz;tauto

theorem Retained.now (st : Retained job x w ls rs pre post) (cut : Interval x w)
    (mz : z ∈ pre ++ post) : reuse z ∈ spine x := by
  rw [cut.order,Slice.full,st.left,st.right]
  rcases List.mem_append.mp mz with q|q
  · exact List.mem_append_left _ (List.mem_map_of_mem q)
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem q))

theorem Retained.survives (st : Retained job x w ls rs pre post) (ord : Ordered job.x c)
    (mz : z ∈ pre ++ post) : z ∉ job.rows.map Prod.snd := by
  have nd := distinct ord
  rw [st.cut] at nd
  intro m
  rcases List.mem_append.mp mz with q|q
  · exact (List.nodup_append.mp nd).2.2 _ q _ (List.mem_append_left _ m) rfl
  exact (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.2 _ m _ q rfl

theorem pair (m : Cross.Model τ A I x c) (d : Bool) : Nonempty (PairAt τ A x d) := by
  cases d
  · exact m.strip true
  exact m.strip false

theorem column (m : Cross.Model τ A I x c) (geo : Geometry τ A x h k)
    (mz : z ∈ spine x) : c.lo z = k.lo z ∧ c.hi z = k.hi z := by
  let d := !z.polarity
  have my := m.plain (d:=!d) mz (by simp [d])
  obtain ⟨P⟩ := pair m d
  obtain ⟨r,_,corr⟩ := Seek.row_of P.ordinary my
  obtain ⟨l,h⟩ := m.shape.bounds d _ my _ _ corr.low corr.high
  obtain ⟨a,b⟩ := geo.bounds d _ my _ _ corr.low corr.high
  exact ⟨l.trans a.symm,h.trans b.symm⟩

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish
