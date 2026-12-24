module

public import DCH.Hull.ChartEpochTicketCleanLeaf
import Mathlib.Tactic

/-! One erase program for arbitrary live points. Each pending point pays for its own subsequent removal. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}

open Maintenance Perturb Filter
variable {η : ℝ}

variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)

open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
variable {src dst : Buckets.Renew.Mem} {out : Buckets.Epoch}
  {e : Buckets.Batch.Extras} {M n fee : ℕ}
  {post : Config} {rep₀ : Sentinels.Symbolic.Report}

open Buckets.Renew.JournalAdapter (launch routed invoke invoke_runs)
open Buckets.Seek.Up.Flat.Feed (bootstrap work growth reserved)
local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock
variable {i : ℕ} {r : Driver.Row}

open Buckets.Seek.Up (Parent Layout)
variable {z : Parent} {tab : Layout} {cap : ℕ}

variable {B : ArchiveRows} {own rest : Rows 6}
open Buckets.First (retain recover extract)


open JoinDelete (inputsAt)
open Epoch.Group
variable {S T : Finset Point} {right : Bool} {live : p∈a.data.live}
  {scope : Option (Finset ℕ)}


open Slot.Primary.Grove (packet)
open Slot.Primary.Grove.Upward (reports prepaid)
open JoinDelete.ReplyPath (remaining)

open Slot.Primary.Grove (Archived tombstones)
open Slot.Primary.Grove.Cleanup (time space Bill)
variable {past : Archived rep j}

open Slot.Primary.Grove.Cleanup (perPath)

set_option maxRecDepth 4096 in
theorem StampedChart.erase_paid (rates : Rates) (big : 256≤j)
    (start : StampedChart hs j s frame past a cap fee) (arg : Argument s p)
    (live : p∈a.data.live) (few : (Owner.removedLines a p live).card<2*rankBudget j)
    (bound : (a.data.frame.epoch.head.blocks.get (Slot.target a p live)).weight≤n) :
    let b := (a.erase p big live).ret
    ∃t m w q fresh,(cleanErase Owner.hidden).Runs s t w (s.size+w) ∧
      StampedChart hs j t frame fresh b m q ∧
      (∀i,(fresh i).lines⊆(past i).lines) ∧
      w+rates.cleanCredit b q n fresh≤rates.cleanCredit a fee n past+rates.cleanBudget hs j n := by
  cases start with
  | initial => exact (Finset.notMem_empty _ live).elim
  | @live _ h c f A eq dis mark pair =>
    by_cases seen : Visible a p live
    · by_cases low : Owner.rankZero a p live
      · obtain ⟨t,k,d,g,w,run,heap,sep,ready,housed,paired,cost⟩ :=
          Mixed.retire_at_leaf rates big mark.serving mark.stored eq dis arg pair low Owner.hidden
            cleanArm (retire_marked a p big live low)
        refine ⟨t,_,w,_,_,run,.live heap sep ⟨housed,ready.root,ready.index⟩ paired,?_,?_⟩
        · intro i
          unfold Owner.retireArchive
          by_cases h : i=Slot.target a p live
          · subst i;rw [Function.update_self,Owner.bottom_empty a p big live low];exact Finset.empty_subset _
          rw [Function.update_of_ne h]
        have delta := Nat.mul_le_mul_right (perPath n) (leaf_count big mark.history low)
        dsimp only [Rates.cleanCredit,Rates.cleanBudget,Rates.eraseBudget]
        omega
      obtain ⟨t,k,d,g,w,B,fresh,run,heap,sep,ready,paired,sub,cost⟩ :=
        mark.clean_high rates eq dis big arg seen low few bound pair
      exact ⟨t,_,w,_,fresh,run,.live heap sep ready paired,sub,(Nat.le_add_right ..).trans cost⟩
    obtain ⟨t,k,g,w,run,heap,sep,ready,paired,_,cost⟩ :=
      mark.postpone_paid rates eq dis p big live arg seen pair
    refine ⟨t,_,w,_,past,run.peak_by_time,.live heap sep ready paired,fun _ => Finset.Subset.refl _,?_⟩
    dsimp only [Rates.cleanCredit,Rates.cleanBudget,Rates.eraseBudget]
    rw [outstanding_hidden big mark.history p live,Nat.succ_mul]
    omega

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
