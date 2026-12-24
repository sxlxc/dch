module

public import DCH.Hull.ChartEpochTicketRecoveryRead
public import DCH.Hull.ChartEpochTicketRecoveryErase
import Mathlib.Tactic

/-! The external legality test is the hull API's own test. Neither
visibility nor the pending set occurs in the precondition on a request. -/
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

open Slot.Primary.Grove (original Archived Postponed tombstones)
open Parametric.Outer Kinetic.Tournament
open TicketTree (Wide)
open TicketTree.Flags (Status flags)
open Merger.Physical.BridgeCode (Script Atom assign load)
namespace Restoration
variable {past : Archived rep j} {R : Finset Point} {ps : List Point}
variable {u v z : Machine} {status : Point → Status} {w : Word}

open LowHistory (Request issued)
variable {d₀ : Bool} {xs : List Request} {count : ℕ}

def edit (d : Bool) : Code := if d then remove else add

def tariff (rates : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) (d : Bool) :=
  if d then allowance rates hs j else insertPrice rates hs j

def bill (rates : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) : List Request → ℕ
  | [] => 0
  | (d,_)::xs => tariff rates hs j d+bill rates hs j xs

theorem tariff_le (rates : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) (d : Bool) :
    tariff rates hs j d≤allowance rates hs j := by
  cases d with
  | true => exact le_rfl
  | false =>
    have le : deposit rates hs j≤Mixed.Forest.unitPrice rates hs j :=
      (Nat.le_add_right ..).trans (Nat.le_add_right ..)
    change insertPrice rates hs j≤_
    unfold insertPrice allowance price
    omega

theorem bill_le (rates : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) (xs : List Request) :
    bill rates hs j xs≤allowance rates hs j*xs.length := by
  induction xs with
  | nil => simp [bill]
  | cons x xs ih =>
    obtain ⟨d,p⟩ := x
    rw [bill,List.length_cons,Nat.mul_succ,Nat.add_comm (allowance rates hs j*xs.length)]
    exact Nat.add_le_add (tariff_le ..) ih

def Legal (S : Finset Point) : List Request → Prop
  | [] => True
  | (d,p)::xs => (editOp d p).legal S ∧ Legal ((editOp d p).apply S) xs

theorem edits_mono (d : Bool) : Monotone (editsCount d) := by
  intro x y h
  cases d <;> simp [editsCount,h]

theorem issued_floor (n : ℕ) (xs : List Request) : n≤ issued n xs := by
  induction xs generalizing n with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨d,p⟩ := x
    exact le_trans (b:=editsCount d n) (by unfold editsCount;split <;> omega) (ih _)

theorem Ready.edit_runs (rates : Rates) (big : 256≤j) (old : Ready u frame past a cap fee R n)
    (legal : (editOp d₀ p).legal (a.data.live ∪ R))
    (lim : n+(pendingPoints a past).card+1≤2^(j+1))
    (room : Within j (editsCount d₀ (a.data.count+R.card))) :
    ∃v w,∃b : State hs baseHeap j,∃m q future U l,
      (edit d₀).Runs (enter u p) v w (u.size+w) ∧ Ready v frame future b m q U l ∧
      b.data.live ∪ U=(editOp d₀ p).apply (a.data.live ∪ R) ∧
      b.data.count+U.card≤editsCount d₀ (a.data.count+R.card) ∧
      l+(pendingPoints b future).card≤n+(pendingPoints a past).card+2 ∧
      w+credit rates b q future U≤credit rates a fee past R+tariff rates hs j d₀ := by
  have now := old.entered p
  cases d₀ with
  | false =>
    obtain ⟨v,w,b,m,q,future,U,go,next,live_,cnt,eq,paid⟩ :=
      now.insert rates big (argument u p) legal (by omega) room
    refine ⟨v,w,b,m,q,future,U,n+1,go,next,live_,cnt.le,?_,paid⟩
    rw [eq];omega
  | true => exact now.erase rates big (argument u p) legal lim room

end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
