module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MaskTrack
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
namespace Exposure
open DisjointCoreCreate.Relabel (Links loc)
open SpineFront
variable {x : Data} {i : ℕ} {d : Bool} {v : Loc} {links : Links}

open GraphRows TwoPhaseEngine Cursor

theorem walked {east : Bool} {n : ℕ} {w : Loc} (p : Physical x h b)
    (walk : Walk h east n v w)
    (start : ∃ z ∈ x.lane b, v.addr = z.addr ∧ ¬ scalarTag h z.addr) :
    ¬ scalarTag h w.addr := by
  induction walk with
  | nil =>
    obtain ⟨z,_,e,safe⟩ := start
    exact e.symm ▸ safe
  | @cons v w y n one _ ih =>
    obtain ⟨z,mz,e,safe⟩ := start
    obtain ⟨t,mt,ok,hit,_⟩ := p.step east mz safe
    let s : Store 6 10 := ⟨fun _ => .ptr v.addr,h⟩
    obtain ⟨a,go,_,q,_⟩ := hopStep_exec (s:=s) rfl one
    obtain ⟨u,go',_,r,_⟩ := hopStep_exec (s:=s) (congrArg Word.ptr e) hit
    cases Option.some.inj (go.symm.trans go')
    exact ih ⟨t,mt,Word.ptr.inj (q.symm.trans r),ok⟩

theorem west (a : Enclosed job mid) : ¬scalarTag job.ext a.left.addr := by
  have lane : Physical job.data job.ext b := ⟨job.post.lanes b,job.post.pins,job.post.targets b⟩
  obtain ⟨_,_,_,eq⟩ := job.post.model.span
  obtain ⟨_,_,post⟩ := job.post.slab
  have mv : job.lo ∈ job.data.lane b := by simp [eq]
  apply walked lane a.westWalk
  exact ⟨_,mv,rfl,fun m => post.decoded _ (by simp) (back mv m).2.1⟩

end Exposure

end DCH.Unified.Merger.PhysMergerFinal.Finish
