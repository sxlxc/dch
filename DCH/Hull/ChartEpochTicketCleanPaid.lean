module

public import DCH.Hull.ChartEpochTicketCleanCount
public import DCH.Hull.ChartEpochTicketStampPaid
public import DCH.Hull.ChartEpochTicketPeel
import Mathlib.Tactic

/-! Use one outstanding credit per postponed point to pay for all its recursive work. -/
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

open Slot.Primary.Grove (Postponed)
open Slot.Primary.Grove.Cleanup (perPath pathRows)
theorem Stamped.history (start : Stamped a s h c f A past) : Postponed a past := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,marked⟩ := start.stored
  exact marked.1.1

def Rates.cleanCredit (r : Rates) (a : State hs baseHeap j) (q n : ℕ)
    (past : Archived rep j) :=
  r.fullCredit a q+outstanding a past*perPath n

def Rates.cleanBudget (r : Rates) (hs : Merger.Spec ops rep φ C) (j n : ℕ) :=
  r.eraseBudget hs j+perPath n

theorem Stamped.clean_high (rates : Rates) (start : Stamped a s h c f A past)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (big : 256≤j) (arg : Argument s p) (seen : Visible a p live)
    (high : ¬Owner.rankZero a p live)
    (few : (Owner.removedLines a p live).card<2*rankBudget j)
    (cap : (a.data.frame.epoch.head.blocks.get (Slot.target a p live)).weight≤n)
    (paired : PairedRoot a.data.idx) :
    let b := (a.erase p big live).ret
    ∃t k d g w B fresh,
      (cleanErase Owner.hidden).Runs s t w (s.size+w) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Stamped b t k d g B fresh ∧ PairedRoot b.data.idx ∧
      (∀i,(fresh i).lines⊆(past i).lines) ∧
      w+rates.cleanCredit b (d.potential g b.data.idx) n fresh+
        13834*(Owner.revealed a p live).length ≤
        rates.cleanCredit a (c.potential f a.data.idx) n past+rates.cleanBudget hs j n := by
  have short : Owner.Solo.Short a p live := (ChainTree.chain_size _).trans_lt few
  have bound : (Owner.Solo.changed a p big live).length<2*rankBudget j := by
    rw [Owner.Solo.after_chain]
    exact (ChainTree.chain_size _).trans_lt ((Finset.card_le_card (Finset.erase_subset _ _)).trans_lt few)
  obtain ⟨t,k,d,g,w,B,r,head,bs,run,heap,sep,ready,pair,_,msg,cost⟩ :=
    start.erase_clean Owner.hidden rates eq dis big arg seen high short bound paired
  rw [msg.before.mass _ (Slot.target_active a p live)] at cap
  have work := (msg.limits cap).1
  rw [Nat.succ_mul] at work
  refine ⟨t,k,d,g,w,B,_,run.peak_by_time,heap,sep,ready,pair,?_,?_⟩
  · intro i
    by_cases h : i=Slot.target a p live
    · subst i;rw [Function.update_self];exact msg.subset.trans (Finset.erase_subset ..)
    rw [Function.update_of_ne h]
  dsimp only [Rates.cleanCredit,Rates.cleanBudget]
  rw [←msg.released big,Nat.add_mul]
  omega

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
