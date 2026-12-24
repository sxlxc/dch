module

public import DCH.Hull.ChartEpochTicketCleanSession
import Mathlib.Tactic

/-! Arbitrary interleavings of insertions at fresh coordinates, deletions and queries up to the second carry. -/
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
open Slot.Primary.Grove.Cleanup (perPath)
open Parametric.Outer Kinetic.Tournament
open LowHistory (Request issued)
namespace DeferredEdits
variable {past : Archived rep j} {R : Finset Point} {xs : List Request}


open Mixed.Forest (unitPrice issued_le quartic_length)

/-- A point is withheld from reinsertion only until a deletion exposes it.
The interpreter does not compute these sets. -/
def Admissible (S R : Finset Point) : List Request → Prop
  | [] => True
  | (false,p)::xs => p∉S ∧ p∉R ∧ Admissible (Insert.insert p S) R xs
  | (true,p)::xs => p∈S ∧ Admissible (S.erase p) (suspended (S.erase p) (Insert.insert p R)) xs

theorem Admissible.length (ok : Admissible S R xs) (n : ℕ) :
    xs.length+2*n+(LowHistory.result S xs).card=S.card+2*LowHistory.issued n xs := by
  induction xs generalizing S R n with
  | nil => simp [LowHistory.issued,LowHistory.result,add_comm]
  | cons x xs ih =>
    obtain ⟨d,p⟩ := x
    cases d with
    | false =>
      obtain ⟨fresh,_,tail⟩ := ok
      have eq := ih tail (n+1)
      rw [Finset.card_insert_of_notMem fresh] at eq
      change xs.length+1+2*n+(LowHistory.result (Insert.insert p S) xs).card=S.card+2*LowHistory.issued (n+1) xs
      omega
    | true =>
      obtain ⟨live,tail⟩ := ok
      have eq := ih tail n
      have size := Finset.card_erase_add_one live
      change xs.length+1+2*n+(LowHistory.result (S.erase p) xs).card=S.card+2*LowHistory.issued n xs
      omega

theorem Admissible.allowed (ok : Admissible S R xs) (big : 256≤j)
    (small : degree j<2*rankBudget j) (lim : LowHistory.issued n xs<degree j^2) :
    Allowed j S R n xs := by
  have bound : degree j^2≤2^(j+1) := by
    refine (Nat.pow_le_pow_left (epoch_scales big).2.2.2.2 2).trans ?_
    exact (Nat.pow_le_pow_right (by omega) (by decide : 2≤32)).trans
      ((Mixed.Capped.thirty_two big).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)))
  induction xs generalizing S R n with
  | nil => trivial
  | cons req xs ih =>
    obtain ⟨d,p⟩ := req
    cases d with
    | false =>
      obtain ⟨new_,absent,tail⟩ := ok
      change LowHistory.issued (n+1) xs<degree j^2 at lim
      have width := (issued_le _ _).trans_lt lim
      exact ⟨new_,width.le.trans bound,.inr ⟨1,width,by simpa using small⟩,absent,ih tail lim⟩
    | true =>
      obtain ⟨live,tail⟩ := ok
      change LowHistory.issued n xs<degree j^2 at lim
      exact ⟨live,⟨1,(issued_le _ _).trans_lt lim,by simpa using small⟩,ih tail lim⟩

open Mixed.Forest.Session (Action)
abbrev edits := Mixed.Forest.Session.updates

theorem before_second (hs : Merger.Spec ops rep φ C) :
    ∃rate,∀{j : ℕ},256≤j → degree j<2*rankBudget j → ∀{u : DeskState},Cold (inside u) j →
      ∀xs : List Action,Admissible ∅ ∅ (edits xs) → LowHistory.issued 0 (edits xs)<degree j^2 →
      ∃v w,∃ b : State hs baseHeap j,∃m q future,
        Calls j (u.size+rate*2^j) ∅ u v w xs ∧
        StampedChart hs j (inside v) u.heap future b m q ∧
        b.data.live=LowHistory.result ∅ (edits xs) ∧ b.data.count=LowHistory.issued 0 (edits xs) ∧
        Within b future (deleted ∅ ∅ (edits xs)) ∧
        w+measured.cleanCredit b q (2*rankBudget j) future≤
          measured.credit (startState hs j) 0+unitPrice measured hs j*(edits xs).length := by
  obtain ⟨rate,run⟩ := session hs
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
  change (edits xs).length≤_
  omega

theorem session_1023 (hs : Merger.Spec ops rep φ C) :
    ∃rate, ∀{u : DeskState},Cold (inside u) 256 →
      ∀xs : List Action,Admissible ∅ ∅ (edits xs) → LowHistory.issued 0 (edits xs)≤1023 →
      ∃v w,∃ b : State hs baseHeap 256,∃m q future,
        Calls 256 (u.size+rate*2^256) ∅ u v w xs ∧
        StampedChart hs 256 (inside v) u.heap future b m q ∧
        b.data.live=LowHistory.result ∅ (edits xs) ∧ b.data.count=LowHistory.issued 0 (edits xs) ∧
        Within b future (deleted ∅ ∅ (edits xs)) ∧
        w+measured.cleanCredit b q (2*rankBudget 256) future≤
          measured.credit (startState hs 256) 0+unitPrice measured hs 256*(edits xs).length := by
  obtain ⟨rate,run⟩ := before_second hs
  exact ⟨rate,fun {_} old xs ok few => run le_rfl (by decide) old xs ok
    (few.trans_lt (by decide))⟩

end DeferredEdits

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
