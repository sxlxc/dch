module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Finish
import all DCH.Unified.Merger.TwoPhaseEngine.EngineRates
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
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

/-- Costs for the physical reverse pass with both the initial setup and
the output reserve. Only the final term for ray traversal depends on fuel. -/
def fee (m n fuel : ℕ) :=
  (1+MergerReplace.oracleCost)*(397*m + (treeRate+17+58)*(m+n+2) + 33) +
  (Refine.opFee + Refine.fixedCost)*(m+2*(n+2)) + 3 +
  (15 + (32*(m+n+2)+7+Cleanup.cost 0 (2*m+2))) + C_slice*fuel

theorem ticket_count (tk : Shelf first s events div) :
    events.length ≤ 2 * (bands first).length + 2 := by
  have small (bs : List (BandAt w τ)) : (bs.flatMap Ticket.ends).length ≤ 2 * bs.length := by
    induction bs with
    | nil => simp
    | cons z zs ih =>
      have le : (Ticket.ends z).length ≤ 2 := by
        cases z with
        | ordinary => exact Nat.zero_le _
        | reversed l r => cases l <;> cases r <;> simp [Ticket.ends,Ticket.endAt]
      rw [List.flatMap_cons,List.length_append,List.length_cons];omega
  obtain ⟨_,_,east,west,stamps⟩ := tk.ordered
  have e := east.1
  have f := west.1
  have mid := small (bands first).reverse
  rw [List.length_reverse] at mid
  rw [←stamps.length_eq,List.length_append,List.length_append]
  omega

theorem Swept.travel (sw : Swept w τ base raw tab s t k) (rep : Repaired raw)
    (p : rep.Packet xs.length) :
    sw.events.length ≤ xs.length+2 ∧ sw.events.length = (PhaseEvent.selections sw.events).card ∧
    ∀ L, Refine.outward L sw.events ≤ bandVolume L raw := by
  have size := (sw.stack.shape.source_size rep p sw.models).1
  exact ⟨(reverse_events sw.models sw.forest).trans size,(sw.separated rep).2,
    fun L => (sw.forest.outward_le L).trans (sw.stack.shape.band_allowance sw.models L)⟩

theorem Swept.charged (sw : Swept w τ base raw tab s t k) :
    TreeBill 0 (archiveReserve sw.edit) k
      ((1+MergerReplace.oracleCost)*setup raw.length sw.ys +
      (Refine.opFee+Refine.fixedCost)*sw.ops.length + C_slice*reverseFuel raw sw.blocks + 2) := by
  obtain ⟨i,le,pre,more⟩ := sw.price
  have init := TreeBill.weighted (p:=0) (w:=i) (q:=archiveReserve sw.ys)
    (b:=setup raw.length sw.ys) (by simpa using pre)
  have step := sw.trace.bounded (b:=Refine.opFee) (fun op m => (sw.fees op m).le)
  have charge := init.seq step
  unfold TreeBill at charge ⊢
  rw [Nat.add_mul Refine.opFee]
  omega

theorem Swept.setup_le (sw : Swept w τ base raw tab s t k) (rep : Repaired raw)
    (p : rep.Packet xs.length) :
    setup raw.length sw.ys ≤ 397*raw.length + (treeRate+17+58)*(raw.length+xs.length+2) + 33 := by
  have len := sw.stack.length
  have count := sw.models.length_eq
  have size := (sw.stack.shape.source_size rep p sw.models).1
  have bound : Journal.volume sw.ys ≤ raw.length+xs.length+2 := by unfold Journal.volume;omega
  exact Nat.add_le_add_right (Nat.add_le_add_left
    ((Journal.size_cost _).trans (Nat.mul_le_mul_left _ bound)) _) _

theorem Completed.charged (result : Completed first s y events div pool scratch extra total)
    (tk : Shelf first s events div) :
    TreeBill 0 (archiveReserve result.sw.edit) total
      (fee (bands first).length xs.length (reverseFuel (bands first) result.sw.blocks)) := by
  have count := ticket_count tk
  have len := result.sw.stack.length
  have edits := result.sw.count
  have turns := (result.sw.travel (history first).repaired (history first).packet).1
  have ops := result.sw.length
  have bound := Nat.mul_le_mul_left (1+MergerReplace.oracleCost)
    (result.sw.setup_le (history first).repaired (history first).packet)
  have shorter := Nat.mul_le_mul_left (Refine.opFee+Refine.fixedCost)
    (show result.sw.ops.length ≤ (bands first).length + 2*(xs.length+2) by omega)
  have charge := result.sw.charged
  unfold TreeBill at charge ⊢
  have eq := result.cost
  simp only [fee,publicationCost,finalCost,Cleanup.cost,reclaimCost,Finmap.keys_empty,
    Finset.card_empty] at eq ⊢
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
