module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Finish
import all DCH.Unified.Merger.TwoPhaseEngine.EngineRates
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Indexed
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
variable {y : State} {scratch extra : Refine.Scratch} {total : ℕ}


/-- Both the lookup prepass and the two outward rays are charged only for
visible columns. A clipped run costs one bounded jump. -/
def fee (m n visible : ℕ) :=
  (1+MergerReplace.oracleCost)*(397*m + (treeRate+17+58)*(m+n+2) + 33) +
  (Refine.opFee + Index.stepFee)*(m+2*(n+2)) + 3 +
  (15 + (32*(m+n+2)+7+Cleanup.cost 0 (2*m+2))) + Wing.C_clip_step*visible +
  preCost m n visible

def columnRate := (2 * Ribbon.unitCost) + Wing.C_clip_step

def unitFee := fee 1 1 183

theorem fee_le (m n : ℕ) : fee m n (3*n+180) ≤ unitFee * (m+n+1) := by
  simp only [unitFee,fee,preCost,Cleanup.cost,reclaimCost]
  ring_nf
  omega

theorem Price.charged {i : ℕ} {sw : Swept w τ base raw tab s t i} (price : Price sw k) :
    TreeBill 0 (archiveReserve sw.edit) k
      ((1+MergerReplace.oracleCost)*setup raw.length sw.ys +
      (Refine.opFee+Index.stepFee)*sw.ops.length + Wing.C_clip_step*clipped w τ raw +
      preCost raw.length xs.length (clipped w τ raw)) := by
  have init := TreeBill.weighted (p:=0) (w:=i) (q:=archiveReserve sw.ys)
    (b:=setup raw.length sw.ys) (by simpa using price.construction)
  have step := sw.trace.bounded (b:=Refine.opFee) (fun op m => (sw.fees op m).le)
  have charge := init.seq step
  have := price.bound
  unfold TreeBill at charge ⊢
  rw [Nat.add_mul Refine.opFee]
  omega

theorem Completed.charged (result : Completed first s y events div pool scratch extra total)
    (tk : Shelf first s events div) :
    TreeBill 0 (archiveReserve result.sw.edit) total
      (fee (bands first).length xs.length (clipped w τ (bands first))) := by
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
  simp only [fee,publicationCost,finalCost,Cleanup.cost,reclaimCost,Finmap.keys_empty,
    Finset.card_empty] at eq ⊢
  omega


open Historical

theorem Completed.amortized (result : Completed first s y events div pool scratch extra total)
    (tk : Shelf first s events div) :
    let S := oldInner w τ
    let V := ((painted τ I K).side b).toFinset
    let T := edited w τ
    TreeBill 0 (archiveReserve result.sw.edit) (total + columnRate * columnPotential S T)
      (fee (bands first).length xs.length (3 * xs.length + 180) +
        columnRate * columnPotential S V) := by
  intro S V T
  have span : clipped w τ (bands first) + columnPotential S T ≤
      columnPotential S V + 3 * xs.length + 180 := (history first).roof_charge
  have use := Nat.mul_le_mul_left (2 * Ribbon.unitCost) span
  have shots := Nat.mul_le_mul_left Wing.C_clip_step span
  have bill := result.charged tk
  simp only [TreeBill,fee,preCost,columnRate,Nat.add_mul,Nat.mul_add] at use shots bill ⊢
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Indexed
