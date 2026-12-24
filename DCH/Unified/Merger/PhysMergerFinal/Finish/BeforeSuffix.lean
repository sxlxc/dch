module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeRegisters
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeBudget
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
namespace Before
open Codec
variable {root N α β k A n : ℕ} {D : Directory} {I J : Inputs} {K G : Finset Point}
  {u : Name} {side flip : Bool} {p : Point} {xs : List Point} {h f : Heap}
  {src out : Start.Memory} {job : Start.Work root I J K G u side flip p xs h f src out}
  {m : Finish.State N} {action : Repair.Suite}

theorem WireInput.suffix_runs (room : R_core ≤ Finish.width N)
    (wire : WireInput (Traversal.indexed α β) D ((Traversal.indexed α β).pricing.balance I K job.x)
      A n job (bank m) action)
    (entry : Shallow (Fuse.indexed α β weight) D root I K u k h job.x p)
    (edit : PerturbedEdit I K side p xs J G flip)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (bound : m.size ≤ A*(volume I+xs.length)+f.keys.card)
    (r : Fin 2 → Word) :
    ∃ s u' k' h' w, (Fuse.suffix room flip action).Runs ((m.extend (Repack.save job.lo job.hi)).extend r) s w
        (Before.space A * (volume I+xs.length)+f.keys.card) ∧
      s.reg (Fuse.Machine.preserve room 9) = .ptr root ∧
      Codec.Stored (Fuse.indexed α β weight) D root J G u' k' h' ∧
      Output flip D I J G p u' s.heap h' f (s.reg (Fuse.Machine.preserve room 0)) ∧
      (∀ q ∈ I.visible, q ≠ p → u' q = u q) ∧
      n + w + k' ≤ k + Before.time A (C_back+(Traversal.indexed α β).pricing.rate) * units I J xs := by
  obtain ⟨t,v,j,g,tail,l,w,exec,top,pending,ret,keep,bill,cap⟩ :=
    wire.finishPending edit bound
  obtain ⟨x,full,masks,initial,order,geo,mask,safe,data,old,solid,bases,used,loc,rfl⟩ := pending.facts
  have seg := order
  rw [Slice.full,←List.append_assoc] at seg
  obtain ⟨z,dst,a,ticks,run,rootAt,stored,output,scan,eq,more⟩ :=
    Fuse.suffix_runs (room:=room) cap exec top entry initial seg geo mask safe data ret old
      (solid entry.extra.2.2.2.2) bases (nextDir edit dir) used r
  refine ⟨_,_,_,_,_,run.mono le_rfl (peak edit initial order),rootAt,stored,output,keep,?_⟩
  rw [entry.fees,Fuse.balance (before job).logical.bare]
  have paid := pay (v:=xs.length) (by unfold units;omega) bill more scan loc eq
  change _ + ((Traversal.indexed α β).pricing.balance J G dst +
    weight*min (Fuse.energy dst) (16*volume J)) ≤ _
  exact le_trans (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_left ..)) _) _) paid

end Before

end DCH.Unified.Merger.PhysMergerFinal.Finish
