module

public import DCH.Hull.ChartEpochTicketTreeSpace
import Mathlib.Tactic

/-! A public-history corollary up to the second promotion. The count and the visibility test use the live point set only. -/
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

open LowHistory (Request Runs result issued)
open Parametric.Outer Kinetic.Tournament
namespace Mixed

namespace Forest

variable {xs : List Request} {n : ℕ}

def VisibleEdits (S : Finset Point) : List Request → Prop
  | [] => True
  | (false,p)::xs => p∉S ∧ VisibleEdits (Insert.insert p S) xs
  | (true,p)::xs => p∈UpperChain S ∧ VisibleEdits (S.erase p) xs

theorem VisibleEdits.length (ok : VisibleEdits S xs) (n : ℕ) :
    xs.length+2*n+(LowHistory.result S xs).card=S.card+2*LowHistory.issued n xs := by
  induction xs generalizing S n with
  | nil => simp [LowHistory.issued,LowHistory.result,add_comm]
  | cons x xs ih =>
    obtain ⟨d,p⟩ := x
    cases d with
    | false =>
      obtain ⟨fresh,tail⟩ := ok
      have eq := ih tail (n+1)
      rw [Finset.card_insert_of_notMem fresh] at eq
      change xs.length+1+2*n+(LowHistory.result (Insert.insert p S) xs).card=S.card+2*LowHistory.issued (n+1) xs
      omega
    | true =>
      obtain ⟨seen,tail⟩ := ok
      have live : p∈S := upperVertices_subset _ (mem_upperChain.mp seen)
      have eq := ih tail n
      have size := Finset.card_erase_add_one live
      change xs.length+1+2*n+(LowHistory.result (S.erase p) xs).card=S.card+2*LowHistory.issued n xs
      omega

theorem issued_le (n : ℕ) (xs : List Request) : n ≤ LowHistory.issued n xs := by
  induction xs generalizing n with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨d,p⟩ := x
    cases d
    · exact (Nat.le_succ n).trans (ih _)
    · exact ih n

theorem VisibleEdits.allowed (ok : VisibleEdits S xs) (big : 256≤j)
    (small : degree j<2*rankBudget j) (lim : LowHistory.issued n xs<degree j^2) :
    Allowed j S n xs := by
  have bound : degree j^2≤2^(j+1) := by
    refine (Nat.pow_le_pow_left (epoch_scales big).2.2.2.2 2).trans ?_
    exact (Nat.pow_le_pow_right (by omega) (by decide : 2≤32)).trans
      ((Capped.thirty_two big).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)))
  induction xs generalizing S n with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨d,p⟩ := x
    cases d with
    | false =>
      obtain ⟨fresh,tail⟩ := ok
      change LowHistory.issued (n+1) xs<degree j^2 at lim
      have width := (issued_le _ _).trans_lt lim
      exact ⟨fresh,width.le.trans bound,.inr ⟨1,width,by simpa using small⟩,ih tail lim⟩
    | true =>
      obtain ⟨seen,tail⟩ := ok
      change LowHistory.issued n xs<degree j^2 at lim
      exact ⟨seen,.inr ⟨1,(issued_le _ _).trans_lt lim,by simpa using small⟩,ih tail lim⟩

theorem before_second (hs : Merger.Spec ops rep φ C) :
    ∃rate,∀{j : ℕ},256≤j → degree j<2*rankBudget j →
      ∀{s : Work 105},Cold s j →
      ∀xs : List Request,VisibleEdits ∅ xs → LowHistory.issued 0 xs<degree j^2 →
      ∃t w,∃ b : State hs baseHeap j,∃m q,
        Trace s t w (rate*2^j+s.heap.keys.card) xs ∧
        RootedChart hs j t s.heap (forest b) b m q ∧
        b.data.live=LowHistory.result ∅ xs ∧ b.data.count=LowHistory.issued 0 xs ∧
        w+measured.fullCredit b q≤measured.credit (startState hs j) 0+bill measured hs j 0 xs := by
  obtain ⟨rate,run⟩ := space hs
  refine ⟨rate,?_⟩
  intro j big few s old xs ok lim
  apply run big old xs (ok.allowed big few lim)
  apply quartic_length big
  have price := ok.length 0
  rw [Finset.card_empty] at price
  have degreeBound := Nat.pow_le_pow_left (epoch_scales big).2.2.2.2 2
  rw [show j^4=j^2*j^2 by ring]
  have enough : 2≤j^2 := by nlinarith
  have bound := Nat.mul_le_mul_left (j^2) enough
  omega

theorem first_1023 (hs : Merger.Spec ops rep φ C) :
    ∃rate,∀{s : Work 105},Cold s 256 →
      ∀xs : List Request,VisibleEdits ∅ xs → LowHistory.issued 0 xs≤1023 →
      ∃t w,∃ b : State hs baseHeap 256,∃m q,
        Trace s t w (rate*2^256+s.heap.keys.card) xs ∧
        RootedChart hs 256 t s.heap (forest b) b m q ∧
        b.data.live=LowHistory.result ∅ xs ∧ b.data.count=LowHistory.issued 0 xs ∧
        w+measured.fullCredit b q≤measured.credit (startState hs 256) 0+bill measured hs 256 0 xs := by
  obtain ⟨rate,run⟩ := before_second hs
  exact ⟨rate,fun {_} old xs ok few => run le_rfl (by decide) old xs ok
    (few.trans_lt (by decide))⟩

end Forest

end Mixed

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
