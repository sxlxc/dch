module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinReverseStart
import Mathlib.Tactic

/-! The density bound covers every active cache on each reverse site, with room for its first raw vertex. -/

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

open Overlay Historical PhysMergerStep
open CertRefine.Seed (Contains)
open DisjointCoreBack.Hull
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
namespace PinUndo
variable {d : Bool} {z : SiteData} {τ : Params}

open TieBookWrapper (Row)
variable {m : Reader} {vs' : View} {v : Loc} {g before : Heap}
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open PinCourse Set SpineCore.Init
variable {x : Data} {w : Loc} {t : Params} {A : Inputs} {c : Columns}

theorem moving_filter {l : List Loc} (sub : l ⊆ job.x.lane (!b)) :
    l.filter (visible job.data) = l.filter (visible job.x) := by
  obtain ⟨_,_,_,_,live,_,_⟩ := job.post.indices
  apply List.filter_congr
  intro y my
  simp only [visible,Enabled,DisjointCoreFront.lane_side live.graph (sub my),job.post.model.other]

theorem reverse_mem (model : Cross.Model t A I job.x c)
    (cert : Certificate t A job.x) (paired : History.Paired t A job.x (!b)) (mz : z ∈ job.rows.map Prod.snd)
    (mem : v ∈ job.x.lane (!b)) (enabled : Enabled job.x v)
    (pos : (v.eval t).1 ∈ Ico (c.lo z) (c.hi z)) (side : z.polarity = b)
    {vs : List Loc} (cov : Covers job.data b z vs) :
    v ∈ vs.take 35 := by
  obtain ⟨_,_,_,_,live,_,_⟩ := job.post.indices
  obtain ⟨before,after_,cut⟩ := job.post.contiguous
  have m : z ∈ spine job.x := by rw [cut];simp [mz]
  have few := Selective.small cert live.graph model paired m (by rw [side];cases b <;> decide)
  have ord := Selective.increasing model (!b)
  unfold Selective.Increasing at ord
  rw [Covers,ite_eq_left side] at cov
  obtain ⟨l,ml,pre,raw,eq,rfl⟩ := cov
  obtain ⟨left,right⟩ := ordered_seed model m side (reverse_kind mz side) ml mem pos
  rw [job.post.model.other] at eq
  rw [moving_filter (job:=job) (l:=raw) (by intro u mu;rw [eq];simp [mu])]
  rw [eq] at mem ord
  rcases List.mem_append.mp mem with hv|hv
  · exact (right.not_gt ((List.pairwise_append.mp ord).2.2 _ hv _ List.mem_cons_self)).elim
  rcases List.mem_cons.mp hv with rfl|hv
  · exact List.mem_cons_self
  have ok : visible job.x v = true := decide_eq_true enabled
  obtain ⟨low,high,rfl⟩ := List.append_of_mem hv
  rw [List.take_succ_cons]
  apply List.mem_cons_of_mem
  rw [List.filter_append,List.filter_cons_of_pos ok]
  apply mem_take
  let include_ : Loc → Bool := fun y => decide (Enabled job.x y ∧
    (y.eval t).1 ∈ Ico (c.lo z) (c.hi z))
  have on : low.filter (visible job.x) = low.filter include_ := by
    apply List.filter_congr
    intro y my
    obtain ⟨step,rest⟩ := List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1
    have lo := left.trans (step _ (List.mem_append_left _ my)).le
    have hi := ((List.pairwise_append.mp rest).2.2 _ my _ List.mem_cons_self).trans pos.2
    have hit : (y.eval t).1 ∈ Ico (c.lo z) (c.hi z) := ⟨lo,hi⟩
    simp only [visible,include_,hit,and_true]
  rw [on]
  change ((job.x.lane (!b)).filter include_).length ≤ 33 at few
  rw [eq,List.filter_append,List.filter_cons,List.filter_append] at few
  split at few <;> simp only [List.length_append,List.length_cons] at few <;> omega

theorem Saved.reverse (a : Saved job vs') (model : Cross.Model t A I job.x c)
    (cert : Certificate t A job.x) (paired : History.Paired t A job.x (!b)) (mz : z ∈ job.rows.map Prod.snd)
    (mem : v ∈ job.x.lane (!b)) (enabled : Enabled job.x v)
    (pos : (v.eval t).1 ∈ Ico (c.lo z) (c.hi z)) (side : z.polarity = b) :
    savedAt vs' bothSamples (.ptr v.cache) := by
  obtain ⟨i,mi,_,vs,got,cov⟩ := a.other.2 _ mz
  have hit := reverse_mem model cert paired mz mem enabled pos side (vs:=vs) cov
  obtain ⟨k,mk,e⟩ := got.2 _ (show v ∈ vs.take (section_ i).length by simpa [section_] using hit)
  exact ⟨_,List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_,mi,List.mem_map.mpr ⟨_,mk,rfl⟩⟩),e.symm⟩

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
