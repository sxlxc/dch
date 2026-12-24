module

public import DCH.Hull.ChartEpochTicketExtend
import Mathlib.Tactic

/-! Deletion of a leaf or a hidden point on the same chart as a full insertion. The paired directory and the three parts of the credit are available on return. -/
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

def SimpleErase (a : State hs baseHeap j) (p : Point) (live : p∈a.data.live) :=
  Visible a p live → Owner.rankZero a p live

theorem PairedRoot.hidden (paired : PairedRoot a.data.idx)
    (p : Point) (big : 256≤j) (live : p∈a.data.live) (invisible : ¬Visible a p live) :
    PairedRoot (a.erase p big live).ret.data.idx := by
  have order := (erase_exact a p big live).index
  unfold Journal.publish at order
  rw [hidden_journal a p big live invisible] at order
  have tree : (a.erase p big live).ret.data.idx.tree=a.data.idx.tree := by rw [order];rfl
  obtain ⟨x,root,cache⟩ := paired
  exact ⟨x,by rw [tree];exact root,by rw [tree];exact cache⟩

set_option maxRecDepth 4096 in
theorem Low.prune_as (old : Low hs j s frame a cap fee) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p) (alt : Routine 37 6) (easy : SimpleErase a p live) :
    let b := (a.erase p big live).ret
    ∃t m w q,(eraseWith alt).Runs s t w (cap+eraseRoom j+frame.keys.card) ∧
      Low hs j t frame b m q ∧ m≤cap+12 ∧ w+q≤fee+removePrice j := by
  cases old with
  | initial _ _ => exact (Finset.notMem_empty _ live).elim
  | live eq dis active paired =>
    by_cases seen : Visible a p live
    · have bottom := easy seen
      obtain ⟨t,k,g,e,n,run,heap,sep,new,_,_,size,paid⟩ :=
        active.leaf_choice eq dis p big live arg alt bottom
      refine ⟨t,_,n,_,run.mono le_rfl ?_,.live heap sep new (paired.remove p big live bottom),size,?_⟩
      · unfold eraseRoom;omega
      · unfold removePrice;omega
    · obtain ⟨t,k,g,n,run,heap,sep,new,_,_,size,paid⟩ :=
        active.hidden_choice eq dis p big live arg alt seen
      have orig := active.room eq
      refine ⟨t,_,n,_,run.mono le_rfl ?_,.live heap sep new (paired.hidden p big live seen),?_,?_⟩
      · unfold eraseRoom;omega
      · omega
      · unfold removePrice;omega

set_option maxRecDepth 4096 in
theorem Low.prune (old : Low hs j s frame a cap fee) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p) (easy : SimpleErase a p live) :
    let b := (a.erase p big live).ret
    ∃t m w q,Terminal.erase.Runs s t w (cap+eraseRoom j+frame.keys.card) ∧
      Low hs j t frame b m q ∧ m≤cap+12 ∧ w+q≤fee+removePrice j :=
  old.prune_as p big live arg Owner.Solo.complete easy

def Rates.pruneBudget (r : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) :=
  r.budget hs j true+extraRate r.comparison*(baseCost (j^4))^2

private theorem combine_prune {before after pre post x y w price rate clock add scale fee : ℕ}
    (base : w+after≤before+price) (tagged : clock+post≤pre+rate)
    (extra : fee+y≤x+add) :
    w+(after+scale*post+y)≤before+scale*pre+x+(price+scale*rate+add) := by
  have mul := Nat.mul_le_mul_left scale ((Nat.le_add_left post clock).trans tagged)
  rw [Nat.mul_add] at mul
  omega

theorem Low.prune_paid_as (old : Low hs j s frame a cap fee) (rates : Rates) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p) (alt : Routine 37 6) (easy : SimpleErase a p live) :
    let b := (a.erase p big live).ret
    ∃t m w q,(eraseWith alt).Runs s t w (cap+eraseRoom j+frame.keys.card) ∧
      Low hs j t frame b m q ∧ m≤cap+12 ∧
      w+rates.fullCredit b q≤rates.fullCredit a fee+rates.pruneBudget hs j := by
  obtain ⟨t,m,w,q,run,next,space,paid⟩ := old.prune_as p big live arg alt easy
  exact ⟨t,m,w,q,run,next,space,combine_prune (scale:=rates.scale) paid
    (a.erase_ok p big live base_mono).2.2 (extraCredit.erase a rates.comparison p big live)⟩

theorem Low.prune_paid (old : Low hs j s frame a cap fee) (rates : Rates) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p) (easy : SimpleErase a p live) :
    let b := (a.erase p big live).ret
    ∃t m w q,Terminal.erase.Runs s t w (cap+eraseRoom j+frame.keys.card) ∧
      Low hs j t frame b m q ∧ m≤cap+12 ∧
      w+rates.fullCredit b q≤rates.fullCredit a fee+rates.pruneBudget hs j :=
  old.prune_paid_as rates p big live arg Owner.Solo.complete easy

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
