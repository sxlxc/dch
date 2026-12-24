module

public import DCH.Hull.ChartEpochTicketLogDispatch
import Mathlib.Tactic

/-! A common program for visible, leaf and hidden deletion with a physical pending-set return value. -/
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

open Slot.Primary.Grove.Cleanup (Log)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem StampedChart.logged_paid (rates : Rates) (big : 256≤j)
    (start : StampedChart hs j s frame past a cap fee) (arg : Argument s p)
    (live : p∈a.data.live) (few : (Owner.removedLines a p live).card<2*rankBudget j)
    (bound : (a.data.frame.epoch.head.blocks.get (Slot.target a p live)).weight≤n)
    (init : Word) :
    let b := (a.erase p big live).ret
    ∃t m w q fresh status ps,
      loggedErase.Runs (recordState s init) (recordState t status) w (s.size+w) ∧
      StampedChart hs j t frame fresh b m q ∧
      (∀i,(fresh i).lines⊆(past i).lines) ∧
      ps.Nodup ∧ ps.toFinset=pendingPoints a past \ pendingPoints b fresh ∧
      (if Visible a p live then
        Log t.heap status ps ∧ pendingPoints b fresh=pendingPoints a past \ ps.toFinset
       else status=.scalar 1 ∧ ps=[] ∧ pendingPoints b fresh=Insert.insert p (pendingPoints a past)) ∧
      w+rates.cleanCredit b q n fresh≤rates.cleanCredit a fee n past+rates.cleanBudget hs j n+inspectTime j := by
  cases start with
  | initial => exact (Finset.notMem_empty _ live).elim
  | @live _ h c f A eq dis before pair =>
    obtain ⟨r,stage,union,input,mark,status⟩ := before.inspect eq dis arg big live
    by_cases seen : Visible a p live
    · by_cases low : Owner.rankZero a p live
      · obtain ⟨t,k,d,g,w,run,heap,sep,ready,housed,paired,cost⟩ :=
          Mixed.retire_at_leaf rates big mark.serving mark.stored union dis input pair low Owner.hidden
            cleanArm (retire_marked a p big live low)
        have call := (cleanErase Owner.hidden).bank_runs (fun _ : Fin 1 => .nil) run
        have full_ := dispatched (t:=t) (status:=.nil) (w:=w) init stage status (by
          rw [actualArm,selected,ite_eq_left seen,ite_eq_left low,ite_eq_left seen];exact call)
        have same := leaf_pending mark.history big low
        refine ⟨t,_,_,_,_,.nil,[],full_,.live heap sep ⟨housed,ready.root,ready.index⟩ paired,
          ?_,List.nodup_nil,?_,?_,?_⟩
        · intro i
          unfold Owner.retireArchive
          by_cases h : i=Slot.target a p live
          · subst i;rw [Function.update_self,Owner.bottom_empty a p big live low];exact Finset.empty_subset _
          rw [Function.update_of_ne h]
        · rw [same,Finset.sdiff_self];rfl
        · rw [ite_eq_left seen]
          exact ⟨rfl,by simpa using same⟩
        have delta := Nat.mul_le_mul_right (perPath n) (leaf_count big mark.history low)
        dsimp only [Rates.cleanCredit,Rates.cleanBudget,Rates.eraseBudget]
        omega
      obtain ⟨t,k,d,g,w,B,fresh,head_,ps,run,heap,sep,ready,paired,sub,nd,diff,log_,left,cost⟩ :=
        mark.logged_high rates union dis big input seen low few bound pair
      have full_ := dispatched (t:=t) (status:=head_) (w:=w) init stage status (by
        rw [actualArm,selected,ite_eq_left seen,ite_eq_right low,ite_eq_left seen];exact run)
      refine ⟨t,_,_,_,fresh,head_,ps,full_,.live heap sep ready paired,sub,nd,diff,?_,by omega⟩
      rw [ite_eq_left seen]
      exact ⟨log_,left⟩
    obtain ⟨t,k,g,w,run,heap,sep,ready,paired,_,cost⟩ :=
      mark.postpone_paid rates union dis p big live input seen pair
    have call := (cleanErase Owner.hidden).bank_runs (fun _ : Fin 1 => .scalar 1) run.peak_by_time
    have full_ := dispatched (t:=t) (status:=.scalar 1) (w:=w) init stage status (by
      rw [actualArm,selected,ite_eq_right seen,ite_eq_right seen];exact call)
    have same := hidden_pending mark.history big live
    refine ⟨t,_,_,_,past,.scalar 1,[],full_,.live heap sep ready paired,
      fun _ => Finset.Subset.refl _,List.nodup_nil,?_,?_,?_⟩
    · rw [same]
      exact (Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_insert _ _)).symm
    · rw [ite_eq_right seen]
      exact ⟨rfl,rfl,same⟩
    dsimp only [Rates.cleanCredit,Rates.cleanBudget,Rates.eraseBudget]
    rw [outstanding_hidden big mark.history p live,Nat.succ_mul]
    omega

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
