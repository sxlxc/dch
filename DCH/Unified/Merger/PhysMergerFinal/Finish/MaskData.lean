module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Recovery
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Compressed
import Mathlib.Tactic

/-! A shallow edit can expose only the two neighboring locator tags.
The physical postpass restores the mask on the replacement interval. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open SpineFront


structure MaskData {root : ℕ} {I J : Inputs} {K G : Finset Point}
    {u : Name} {side flip : Bool} {q : Point} {L : List Point}
    {h f : Heap} {s out : Start.Memory}
    (job : Start.Work root I J K G u side flip q L h f s out)
    (x : Data) (masks : ℕ → Prop) : Prop where
  masked : ∀ i, masks i → i ∈ job.x.all.map Loc.addr ∧ scalarTag h i
  complete : (∀ i, Deep job.x i → i ≠ job.lo.addr → i ≠ job.hi.addr → scalarTag h i) →
    ∀ i, Deep x i → masks i ∨ i ∈ ((job.lo :: job.vs) ++ [job.hi]).map Loc.addr
  span : ∃ pre mid post, x.lane side = pre ++ (mid ++ post) ∧
    mid.map Loc.addr = ((job.lo :: job.vs) ++ [job.hi]).map Loc.addr

namespace Codec

structure Pending (P : Invariant) (d : Directory) (root : ℕ) (I : Inputs)
    (K : Finset Point) (u : Name) (k : ℕ) (h : Heap) (x : Data) (masks : ℕ → Prop) : Prop where
  layout : ∃ logical, FundedAt P d root I K u k logical x ∧
    Packed masks logical h ∧ (∀ i, masks i → Interior x i)

end Codec

end DCH.Unified.Merger.PhysMergerFinal.Finish
