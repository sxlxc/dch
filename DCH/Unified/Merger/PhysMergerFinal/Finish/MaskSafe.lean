module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MaskSwitch
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinDeliver
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceLookup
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

open GraphRows
variable {g : Heap} {name : Name} {w : SpineBack.Window}

theorem valid (a : Enclosed job mid) {index : ℕ} (graph : Graph x index g) (logic : BareLogical x J G name)
    (lane : ∀ d, x.lane d = (job.data.lane d).map (loc links))
    (same : ∀ v, (loc links v).shortcut = v.shortcut)
    {dst : Heap}
    (tags : ∀ d, ∀ v ∈ job.data.lane d, scalarTag dst v.addr ↔ scalarTag job.ext v.addr)
    (empty : ∀ d, (w.cuts d).mid = []) (order : spine x = w.sites.full)
    (limit : w.limit = Block.originLimit b a.left) :
    Repair.SafeMask x w dst := by
  have safe := fun {d v} (mv : v ∈ x.lane d) => shelter lane same tags mv
  refine ⟨fun _ _ mv => safe mv,by simp [empty],?_,?_⟩
  · intro d i hit bad
    rw [limit,Block.originLimit] at hit
    split at hit
    · cases Word.ptr.inj hit
      exact west a ((tags _ _ a.west).mp bad.2)
    contradiction
  intro z mz kind mask
  have mem : z ∈ spine x := by simp [order,Slice.full,mz]
  obtain ⟨_,model⟩ := (SpineBack.models_before logic).exists
  obtain ⟨mv,no⟩ := high graph model mem kind
  exact no (safe mv mask)

end Exposure

end DCH.Unified.Merger.PhysMergerFinal.Finish
