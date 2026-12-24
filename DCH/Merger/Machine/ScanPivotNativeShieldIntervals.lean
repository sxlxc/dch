module

public import DCH.Merger.Machine.ScanPivotNativeShieldRetain
import Mathlib.Tactic

/-! One reserve suffices for any sequence whose edit positions are internal to the seeded intervals and preserve their endpoints. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Shield
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

open History
variable {before after : History.State} {jobs : List Request} {time peak : ℕ} {log_ : Trace}
variable {intervals : List Interval}

theorem retained (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped log_)
    (guards : ∀a∈intervals,Guarded before.input wallet a)
    (inside : ∀e∈jobs,Inside intervals e.point) :
    Covered before.input jobs log_ ∧ new_=wallet ∧ ∀a∈intervals,Guarded after.input new_ a := by
  induction run with
  | nil => exact ⟨trivial,rfl,guards⟩
  | cons head _ ih =>
    have off := was_exclusive head.eligible.away head.eligible.exclusive
    obtain ⟨test,same,kept⟩ := head.receipt.retain head.ready off head.eligible.edit guards
      (inside _ List.mem_cons_self)
    obtain ⟨rest,bank,next⟩ := ih (head.update ▸ kept) (fun _ m => inside _ (List.mem_cons_of_mem _ m))
    exact ⟨⟨.inr test,head.update ▸ rest⟩,bank.trans same,next⟩

def Last (I : Inputs) (d : Bool) :=
  (I.visible.filter fun q => decide (q∈I.side d)).getLast?

def Primed (I : Inputs) (wallet : Wallet) := Relay.Valid I wallet ∧
  ∀d u,Last I d=some u → ∃x,wallet d=some (u,x)

def Stable (I : Inputs) (a : Interval) := a.lo∈I.visible ∧ Last I a.side=some a.hi ∧
  a.lo.1<a.hi.1 ∧ ∀x∈I.side (!a.side),x.1<a.hi.1 → ¬Scan.strictTurn a.lo x a.hi

theorem Stable.guarded {a : Interval} (span : Stable I a) (off : exclusive I) (seed : Primed I wallet) :
    Guarded I wallet a := by
  obtain ⟨lo,hi,lt,line⟩ := span
  obtain ⟨x,hit⟩ := seed.2 _ _ hi
  have val := seed.1 _ _ _ hit
  refine ⟨_,lo,val.1,lt,hit,?_⟩
  rcases Relay.Directed.vertices off val.2.1 val.1.1 with rfl|other
  · exact .inl rfl
  · exact .inr (line _ other.1 other.2.1)

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
