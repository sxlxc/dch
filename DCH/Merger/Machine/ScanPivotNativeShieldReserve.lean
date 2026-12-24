module

public import DCH.Merger.Machine.ScanPivotNativeShieldCreate
import Mathlib.Tactic

/-! The same marks and register addresses survive every edit in a retained interval. Alongside the linear traversal bound, the exposed potential supports composition with subsequent merger calls. -/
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

open History Boundary
open Rebound (potential)
variable {before after : History.State} {jobs : List Request} {time peak : ℕ} {log_ : Trace}
variable {intervals : List Interval}

def spot (wallet : Wallet) (d : Bool) : Spot :=
  match wallet d with
  | none => .start
  | some (u,_) => .vertex u
def marks (wallet : Wallet) : Marks := fun d => .regular (spot wallet d)

theorem holds (wallet : Wallet) : Match wallet (marks wallet) := by
  intro d
  unfold marks spot
  cases hit : wallet d with
  | none => exact hit
  | some pair =>
    obtain ⟨u,x⟩ := pair
    exact ⟨_,hit⟩

theorem live (wallet : Wallet) : Boundary.Live (marks wallet) := by
  intro d
  cases h : wallet d <;> simp [marks,spot,Boundary.mark,h]

theorem reserve : potential I f wallet (marks wallet)≤2840*RimDelete.count I := by
  have cap := Handoff.cap (I:=I) (f:=f) (wallet:=wallet) (a₀:=spot wallet)
  have eq : Boundary.total I f wallet (marks wallet)=Handoff.total I f wallet (spot wallet) := rfl
  rw [Rebound.potential,eq,RimDelete.count]
  omega

theorem stationary (same : trim wallet d p=wallet) : move (marks wallet) d p=marks wallet := by
  funext g
  by_cases eq : g=d
  · subst g
    have ne : Boundary.mark (marks wallet d)≠.vertex p := by
      intro key
      obtain ⟨x,h⟩ := (holds wallet d).held _ key
      have hit := congrFun same d
      simp [trim,h] at hit
    simp [move,retire,ne]
  · simp [move,eq]

theorem through (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped log_)
    (guards : ∀a∈intervals,Guarded before.input wallet a)
    (inside : ∀e∈jobs,Inside intervals e.point) :
    Through (marks wallet) before.input jobs log_ (marks wallet) := by
  induction run with
  | nil => rfl
  | @cons s u t e es a b i time peak b₁ b₂ a₁ a₂ log_ xs ys f M F c w z head _ ih =>
    have off := was_exclusive head.eligible.away head.eligible.exclusive
    obtain ⟨test,same,kept⟩ := head.receipt.retain head.ready off head.eligible.edit guards
      (inside _ List.mem_cons_self)
    have eq := (head.receipt.resolve_right (fun h => h.1 test)).2.2.1
    have steady := stationary (eq.symm.trans same)
    refine ⟨marks c,?_,?_⟩
    · rw [Motion,ite_eq_left test];exact steady.symm
    · have tail := ih (head.update ▸ kept) (fun _ m => inside _ (List.mem_cons_of_mem _ m))
      rw [head.update,same] at tail;exact tail

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
