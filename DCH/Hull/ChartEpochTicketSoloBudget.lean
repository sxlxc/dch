module

public import DCH.Hull.ChartSlotOwnerPinSoloFew
public import DCH.Hull.ChartEpochTicketBurst
import Mathlib.Tactic

/-! The changed chunk, including all its line writes, and the final secondary erasure use exactly the supplemental credit budget of the deletion. -/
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


theorem Serving.expense_publish (start : Serving a s h c f A)
    (big : 256≤j) (seen : Visible a p live) (small : Owner.Solo.Short a p live) (M : ℕ) :
    let b := (a.erase p big live).ret
    let ids := (Owner.Solo.prior a p live).map a.book.tag
    let rs := Writer.reports (rankBudget j) (Owner.Solo.changed a p big live)
    let cmd := Sentinels.Symbolic.Call.publish ids rs
    let extra := allowance M c a.data.idx ids b.book.tag rs
    (one b a.data.idx cmd).time≤(a.erase p big live).time ∧
    extra+charge j+extraCredit b M≤extraCredit a M+extraRate M*(baseCost (j^4))^2 := by
  let b := (a.erase p big live).ret
  let ids := (Owner.Solo.prior a p live).map a.book.tag
  let rs := Writer.reports (rankBudget j) (Owner.Solo.changed a p big live)
  let cmd := Sentinels.Symbolic.Call.publish ids rs
  have posted := extraCredit.erase a M p big live
  have price := (erase_exact a p big live).price
  have journal := Owner.Solo.short_journal a p big live seen small
  dsimp only at posted
  unfold Journal.publish at price
  rw [journal] at posted price
  constructor
  · change _+((one b a.data.idx cmd).time+
      (batch b (one b a.data.idx cmd).ret.data [.erase (a.book.tag p)]).time)+1≤_ at price
    exact (Nat.le_add_right ..).trans ((Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans price))
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,layout,_⟩ := start.active
    have names : c.tag=b.book.tag := layout.ranks.tag
    have decode : c.point=b.book.decode := layout.ranks.names.decode
    have level : c.exponent=j := layout.ranks.names.level
    have same := same_allowance (d:=bookConfig b.book j) M decode names level a.data.idx ids rs
    rw [names] at same
    rw [same]
    exact posted

theorem Selected.expense (start : Selected a s h c f A p live S T right)
    (big : 256≤j) (seen : Visible a p live) (small : Owner.Solo.Short a p live) (M : ℕ) :
    let b := (a.erase p big live).ret
    let ids := (Owner.Solo.prior a p live).map a.book.tag
    let rs := Writer.reports (rankBudget j) (Owner.Solo.changed a p big live)
    let cmd := Sentinels.Symbolic.Call.publish ids rs
    let extra := allowance M c a.data.idx ids b.book.tag rs
    (one b a.data.idx cmd).time≤(a.erase p big live).time ∧
    extra+charge j+extraCredit b M≤extraCredit a M+extraRate M*(baseCost (j^4))^2 :=
  start.serving.expense_publish big seen small M

private theorem chain_cap (S : Finset Point) : (UpperChain S).length ≤ S.card := by
  simp only [UpperChain,List.length_mergeSort,Finset.length_toList]
  exact Finset.card_le_card fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h)

theorem solo_credit (S T : Finset Point) (big : 256≤j) (few : (S∪T).card<2*rankBudget j) :
    Owner.Solo.credit (inputsAt false S T) ≤ 5212*j := by
  have low := (chain_cap S).trans (Finset.card_le_card (Finset.subset_union_left (s₂:=T)))
  have high := (chain_cap T).trans (Finset.card_le_card (Finset.subset_union_right (s₁:=S)))
  have lim : rankBudget j≤j := (epoch_parameters big).2.2.2.1
  change 1303*((UpperChain S).length+(UpperChain T).length-_)≤_
  omega

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
