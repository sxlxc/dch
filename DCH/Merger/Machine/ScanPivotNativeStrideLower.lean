module

public import DCH.Merger.Machine.ScanPivotNativeStrideCall
import Mathlib.Tactic

/-! An incoming mixed edge starts at least as far along the opposing chain as any earlier retained contact. Thus either chosen search preserves the same lower bound. -/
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

namespace Zig.Stride
open March Memo Trim Glide Region Anchor Relay
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet new_ : Wallet}

theorem lower_edge (cut : I.visible=left++p::right)
    (m : u∈I.visible) (lt : u.1<p.1) (at_ : b∈left.getLast?) : u.1≤b.1 := by
  have adj := (prev_iff cut).mp at_
  exact le_of_not_gt (fun h => lt.not_ge (adj.2.2.2 _ (mem_upperChain.mp m) h))

theorem prior_rank (le : u.1≤b.1) : rank f u P≤prefixLen P b := by
  unfold rank
  cases h : prior f u with
  | none => simp
  | some x => exact prefix_mono (((asc (show x∈prior f u from h)).2).le.trans le)

theorem Move.lower (mv : Move I d p left (y::right) f wallet F j)
    (law : Law I f) (valid : Relay.Valid I wallet) (ok : I.Legal)
    (hp : p∈I.side d) (dis : exclusive I) (cut : I.visible=left++p::y::right)
    (own : y∈I.side d) (hit : wallet d=some (u,x)) (le : u.1≤y.1) :
    j+rank f u (I.side (!d))≤rank F y (I.side (!d)) := by
  have vis := (valid _ _ _ hit).1.2
  have adj : Adjacent (upperVertices I.points) p y := (prev_iff (show I.visible=(left++[p])++y::right by simpa using cut)).mp (by simp)
  cases mv with
  | regular no path =>
    obtain ⟨_,start,stop⟩ := (path.sweep law ok hp dis cut).2.2 y rfl own
    by_cases end_ : u.1=y.1
    · obtain rfl := upperVertex_x_injective (mem_upperChain.mp vis) adj.2.1 end_
      exact stop
    refine le_trans (Nat.add_le_add_left ?_ _) start
    have low := le_of_not_gt (fun h => (le.lt_of_ne end_).not_ge (adj.2.2.2 _ (mem_upperChain.mp vis) h))
    rcases low.eq_or_lt with eq|lt
    · obtain rfl := upperVertex_x_injective (mem_upperChain.mp vis) adj.1 eq
      exact seeded_monotone cut
    have exists_ := no ⟨_,rfl,own⟩
    obtain ⟨b,where_⟩ := Option.ne_none_iff_exists'.mp
      (show mixed I left.getLast? p≠none from fun none => exists_ ⟨none,_,_,hit,lt⟩)
    have last := ((mixed_iff _ _ _ _).mp where_).1
    exact le_trans (prior_rank (lower_edge cut vis lt last))
      (seeded_floor dis law hp cut last (Anchor.contact dis hp cut where_).1)
  | @leap v q z R j at_ side _ link lt path =>
    obtain rfl : y=z := Option.some.inj at_
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (link.symm.trans hit))
    exact (progress law ok valid dis cut at_ side link lt path).2.2

end Zig.Stride

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
