module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeFinish
import Mathlib.Tactic

/-! The pre-existing sweep ledger before the separately charged normalization pass. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace Normal
open Start Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine ArchiveWindow
open DCH.Unified.JoinDelete Cleanup

open Launch (oldInner edited family)
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h₀ f₀ : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h₀ f₀ src out} {τ : Params}
  {tab : CandidateTable (edited w τ)} {h g f base : Heap} {v m : Word} {es : List Entry}


open Second Refine MergerCharges
open Second.Direction (Keeps bit)

variable {s t : State} {ys zs : List SiteData} {raw : List (BandAt w τ)}
  {k : ℕ} {target : Refinement.RunMem} {elapsed : ℕ} {seed : CursorMem} {a : Enclosed w seed}

open Refinement (First rack arena active)
open GuardWindowBridge Schedule DisjointCoreBack
variable {events : List Event} {div : Heap} {pool : Finset Point}
variable {first : First a target elapsed τ}


open Indexed (columnRate clipped preCost)
variable {y : State} {scratch extra : Refine.Scratch} {total : ℕ}

theorem Completed.charged (result : Completed first s y events div pool scratch extra total)
    (tk : Shelf first s events div) :
    TreeBill 0 (archiveReserve result.sw.edit) (total-result.normalizeCost-1)
      (Indexed.fee (bands first).length xs.length (clipped w τ (bands first))) := by
  have count := ticket_count tk
  have len := result.sw.stack.length
  have edits := result.sw.count
  have turns := (result.sw.travel (history first).repaired (history first).packet).1
  have ops := result.sw.length
  have bound := Nat.mul_le_mul_left (1+MergerReplace.oracleCost)
    (result.sw.setup_le (history first).repaired (history first).packet)
  have shorter := Nat.mul_le_mul_left (Refine.opFee+Index.stepFee)
    (show result.sw.ops.length ≤ (bands first).length + 2*(xs.length+2) by omega)
  have charge := result.price.charged
  unfold TreeBill at charge ⊢
  have eq := result.cost
  simp only [Indexed.fee,publicationCost,finalCost,Cleanup.cost,reclaimCost,Finmap.keys_empty,
    Finset.card_empty] at eq ⊢
  omega


open Historical

theorem Completed.amortized (result : Completed first s y events div pool scratch extra total)
    (tk : Shelf first s events div) :
    let S := oldInner w τ
    let V := ((painted τ I K).side b).toFinset
    let T := edited w τ
    TreeBill 0 (archiveReserve result.sw.edit) (total-result.normalizeCost-1 + columnRate * columnPotential S T)
      (Indexed.fee (bands first).length xs.length (3 * xs.length + 180) +
        columnRate * columnPotential S V) := by
  intro S V T
  have span : clipped w τ (bands first) + columnPotential S T ≤
      columnPotential S V + 3 * xs.length + 180 := (history first).roof_charge
  have use := Nat.mul_le_mul_left (2 * Ribbon.unitCost) span
  have shots := Nat.mul_le_mul_left Wing.C_clip_step span
  have bill := result.charged tk
  simp only [TreeBill,Indexed.fee,preCost,columnRate,Nat.add_mul,Nat.mul_add] at use shots bill ⊢
  omega


theorem Completed.count (result : Completed first s y events div pool scratch extra total) :
    result.sw.zs.reverse.length + result.sw.edit.length ≤ (bands first).length + xs.length + 2 := by
  have len := result.sw.stack.length
  have edits := result.sw.count
  have turns := (result.sw.travel (history first).repaired (history first).packet).1
  omega

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish
