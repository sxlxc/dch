module

public import DCH.Hull.ChartEpochTicketRecoveryHistory
import Mathlib.Tactic

/-! A cold run starts with an empty flag table and zero pending credit.
The full charge includes every inspection and every reinsertion. -/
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

open LowHistory (Request)
open Mixed.Forest.Session (Action)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
variable {actions : List Action} {time peak count : ℕ}

open Mixed (actual_work initialRate quartic Capped)
open Mixed.Forest (price_capped quartic_length)
variable {xs : List Request}

theorem price_bound (rates : Rates) (hs : Merger.Spec ops rep φ C) :
    Capped (allowance rates hs) 10 := by
  have scan : Capped probeTime 1 :=
    ((Capped.const TicketTree.Flags.budget).mul (Capped.linear.add (Capped.const 1))).add
      (Capped.const 4)
  have check : Capped inspectTime 1 :=
    (((Capped.const TicketTree.issueRate).mul (Capped.linear.add (Capped.const 1))).add
      ((Capped.const 8).mul Capped.linear)).add (Capped.const 57)
  exact (((price_capped rates hs).add ((Capped.const 2).mul scan)).add (Capped.const 200)).add check

def ColdStart (u : Machine) (j : ℕ) :=
  Cold (work u) j ∧ u.reg (mount 0)=.nil ∧ u.reg (mount 16)=.nil ∧ u.reg (mount 17)=.nil

theorem pending_start (hs : Merger.Spec ops rep φ C) (j : ℕ) :
    pendingPoints (startState hs j) (original (startState hs j))=∅ :=
  Finset.card_eq_zero.mp ((pending_count (.start _)).trans (outstanding_original _))

theorem initial_credit (hs : Merger.Spec ops rep φ C) (big : 256≤j) :
    credit measured (startState hs j) 0 (original (startState hs j)) ∅=
      measured.credit (startState hs j) 0 := by
  rw [credit,pending_start,Finset.card_empty,Nat.mul_zero,Nat.mul_zero,Nat.add_zero,
    Rates.cleanCredit,outstanding_original,Nat.zero_mul,Nat.add_zero,Rates.fullCredit,
    extraCredit.zero (startState hs j) _ big rfl rfl,Nat.add_zero]

theorem Legal.length (ok : Legal S xs) (n : ℕ) :
    xs.length+2*n+(LowHistory.result S xs).card=S.card+2*LowHistory.issued n xs := by
  induction xs generalizing S n with
  | nil => simp [LowHistory.issued,LowHistory.result,add_comm]
  | cons x xs ih =>
    obtain ⟨d,p⟩ := x
    cases d with
    | false =>
      obtain ⟨fresh,tail⟩ := ok
      change p∉S at fresh
      have eq := ih (S:=Insert.insert p S) tail (n+1)
      rw [Finset.card_insert_of_notMem fresh] at eq
      change xs.length+1+2*n+(LowHistory.result (Insert.insert p S) xs).card=S.card+2*LowHistory.issued (n+1) xs
      omega
    | true =>
      obtain ⟨live,tail⟩ := ok
      change p∈S at live
      have eq := ih (S:=S.erase p) tail n
      have size := Finset.card_erase_add_one live
      change xs.length+1+2*n+(LowHistory.result (S.erase p) xs).card=S.card+2*LowHistory.issued n xs
      omega

abbrev edits := Mixed.Forest.Session.updates

theorem start (hs : Merger.Spec ops rep φ C) (big : 256≤j)
    (old : ColdStart u j) (legal : Legal ∅ (edits actions))
    (room : Within j (LowHistory.issued 0 (edits actions))) (small : j^10*(edits actions).length≤2^j) :
    ∃v w,∃b : State hs baseHeap j,∃m q future U l,
      Calls j (u.size+w+pathTime j) ∅ u v w actions ∧ Ready v u.heap future b m q U l ∧
      b.data.live ∪ U=LowHistory.result ∅ (edits actions) ∧
      b.data.count+U.card≤LowHistory.issued 0 (edits actions) ∧
      l+(pendingPoints b future).card≤2*(edits actions).length ∧
      w+credit measured b q future U≤measured.credit (startState hs j) 0+
        bill measured hs j (edits actions) := by
  obtain ⟨cold,root_,count_,power⟩ := old
  have first := Ready.initial hs cold root_ count_ power
  have live_ : (startState hs j).data.live ∪ ∅=∅ := by rw [Finset.union_empty];rfl
  have cap_ : 2*(edits actions).length≤2^(j+1) := by
    rw [pow_succ']
    apply Nat.mul_le_mul_left
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans small
  have run := execute (actions:=actions) (count:=0) measured big first
    (by rw [live_];exact legal) (by rw [Finset.card_empty];exact le_rfl) room
    (by rw [pending_start,Finset.card_empty,Nat.zero_add];exact cap_)
  rw [live_,initial_credit hs big,pending_start,Finset.card_empty,Nat.zero_add] at run
  exact run

end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
