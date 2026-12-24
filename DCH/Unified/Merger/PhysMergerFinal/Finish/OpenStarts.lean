module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenMoved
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
set_option maxHeartbeats 220000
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
set_option maxHeartbeats 1400000
namespace Block
open DisjointCoreCreate Relabel
open ArchiveNames
open Assemble
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {ctx : Context q} {c : Records q ctx} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

open GraphRows
variable {a' : Body q c} {name : Name}


variable {us left right vs leading trailing : List SiteData} {l r' : Bool}

namespace Expanded

local notation "present" => a'.movingData us vs rim
local notation "grouped" => expandedSlice q us leading trailing vs

variable (exp : Expanded q ctx us left right vs l r')
  (rows : ctx.rows = leading ++ revised q ++ trailing)


open EnclosedSpan PhysMergerStep Excursion
open SpineCore.Init

include exp rows

theorem starts {handle word : Word}
    (booked : Booked D k q ctx)
    (fill : Fuse.AlignedFill q (us ++ left) (right ++ vs) l r' leading trailing)
    (pick : Chosen left l handle) (rec_ : Recovered job l handle word)
    (graph : Graph present c.plan.hull.root g) (logic : BareLogical present J G name)
    (sw : w.sites = grouped) (lmt : w.limit = Opened.startLimit b l a.left word) :
    Selective.Starts present w J G := by
  have live := accessible exp.outside booked.built booked.edit fill pick
  have map (d) : (present).lane d = (job.data.lane d).map (loc (relabel q)) := rfl
  have use := begin_moved (l:=q.selected.ls) (t:=q.selected.rs)
    graph (map (!b)) live rec_
  have prior := walk_start (a:=a) (zs:=w.sites.mid) (l:=q.selected.ls)
    (t:=q.selected.rs) (word:=w.limit b) graph (map b)
    ((congrFun lmt b).trans (ite_eq_left rfl))
  obtain ⟨_,_,prev⟩ := job.post.slab
  obtain ⟨lo,hi⟩ := exp.streams (g:=a'.join.t.heap) (rim:=rim) a'.alloc
  have stationary : ∀ z ∈ sta q, Incident.site (relabel q) z ∈ History.plain present (!b) := by
    intro z mz
    rw [lo]
    exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_append_left _ mz))
  have changed : ∀ z ∈ leading ++ revised q ++ trailing, Incident.site (relabel q) z ∈ History.plain present b := by
    intro z mz
    rw [hi,rows]
    exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_append_left _ mz))
  have pol : ∀ z ∈ leading ++ revised q ++ trailing, z.polarity = b := by
    rw [←rows]
    exact fun z m => (exp.valid.extra.changed z m).polarity
  unfold Selective.Starts
  filter_upwards [use,prior,models prev.logical,models_before logic,
    CutList.edit_stationary_iff booked.edit,q.selected.passages,fill,job.post.model.exact]
    with t moved close oldM newM fixed trace data exact_
  obtain ⟨first,d,sp⟩ := trace
  obtain ⟨_,⟨m⟩⟩ := Boundary.traced d
  have same := (fixed (!b)).mpr rfl
  obtain ⟨plan⟩ := EnclosedSpan.Plan.exists first d oldM same exp.outside.cut m
  obtain ⟨piece⟩ := plan.choices
  obtain ⟨west,east,al⟩ := data first d sp _ m plan piece
  obtain ⟨start,finish,original,replacement⟩ := plan.exchange exp.outside oldM same q piece
    booked.edit booked.search booked.clean west east al newM stationary changed
  let cols := Axis.columns t (painted t J G) present
  have at_ : ∀ z ∈ w.sites.mid.head?, cols.lo z = start := by
    rw [sw]
    exact head_at replacement
  intro side
  by_cases active : l = true
  · obtain ⟨low,_⟩ := al.west.2 (west.symm.trans active)
    have initial := initial_open q plan piece booked.edit booked.search booked.clean
      (west.symm.trans active) al newM changed pol
    by_cases e : side = b
    · subst side
      rw [sw]
      intro z m ne
      exact (ne (initial z m).symm).elim
    have ne : side = !b := by cases b <;> cases side <;> first | rfl | contradiction
    subst side
    have lo_ := plan.old_left exp.outside oldM same low active
    rw [List.append_assoc] at original
    have first_ := interval_head (by rw [plan.old_low exp.outside low active];simp) lo_ original
    obtain ⟨line,read⟩ := plan.pull_left oldM same q low booked.built booked.edit
    have input := pick active _ _ (plan.old_low exp.outside low active) _ read.stroke
    obtain ⟨geo,_,owners⟩ := exact_ (!b)
    rw [lmt,Opened.startLimit,ite_eq_right (show (!b) ≠ b by simp),ite_eq_left active]
    exact moved active line.b read.last input
      ⟨first.pass.ctx.chains _,owners,geo.apart,geo.region⟩ _ _ read.bracket
      low.data.start (plan.left_anchor oldM same low).2 (left_below plan low).le
      cols w.sites.mid (fun z mz => (at_ z mz).trans first_.symm)
  have off : l = false := Bool.eq_false_iff.mpr active
  have closed := west.symm.trans off
  have le := le_of_not_gt (mt Boundary.west_eq.mpr (by rw [closed];decide))
  have empty : left = [] := List.length_eq_zero_iff.mp (by rw [exp.outside.low,off];rfl)
  have one := old_interval first.pass.ctx.toSlab first.pass.frontRows oldM same
  have ne : job.rows.map Prod.snd ≠ [] := by
    rw [←first.pass.frontRows]
    simp [List.ne_nil_of_length_pos first.pass.ctx.nonempty]
  rw [empty,List.nil_append] at original
  have start_ := interval_head ne one original
  by_cases eq : side = b
  · subst side
    apply close first.pass.ctx.toSlab cols
    intro z mz _
    have eq := (at_ z mz).trans start_.symm
    exact ⟨eq.ge,eq.le.trans le⟩
  rw [sw]
  intro z mz diff
  have label := initial_closed q plan piece booked.edit booked.search booked.clean closed al z mz
  rw [label] at diff
  cases b <;> cases side <;> contradiction

end Expanded
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
