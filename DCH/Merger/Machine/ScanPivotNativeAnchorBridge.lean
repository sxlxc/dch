module

public import DCH.Merger.Machine.ScanPivotNativeSwingAccounting
import Mathlib.Tactic

/-! Reuse a mixed incoming edge on a cold guard. The conditional source is read from the existing permanent bridge field. -/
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

namespace Zig.Anchor
open March Memo Glide
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

variable {b : Point}

def seeded (I : Inputs) (f : Mate) (left : List Point) (p : Point) : Mate :=
  Function.update f p (prior f p <|> mixed I left.getLast? p)

theorem seeded_p (cut : I.visible=left++p::right) :
    prior (seeded I f left p) p=(prior f p <|> mixed I left.getLast? p) := by
  let o := prior f p <|> mixed I left.getLast? p
  have all_ : ∀z∈o,z.1<p.1 := by
    unfold o
    cases eq : prior f p with
    | none =>
      intro z hz
      have old : mixed I left.getLast? p=some z := hz
      exact ((prev_iff cut).mp ((mixed_iff _ _ _ _).mp old).1).2.2.1
    | some x =>
      intro z hz
      have same : x=z := Option.some.inj hz
      exact same ▸ (asc (show x∈prior f p from eq)).2
  change ((Function.update f p o) p).filter _=o
  rw [Function.update_self]
  cases eq : o with
  | none => rfl
  | some x => simp [Option.filter,all_ x eq]

theorem seeded_y (ne : y≠p) : prior (seeded I f left p) y=prior f y := by
  simp [seeded,prior,ne]

theorem seeded_monotone (cut : I.visible=left++p::right) :
    rank f p P≤rank (seeded I f left p) p P := by
  unfold rank
  rw [seeded_p cut]
  cases prior f p <;> simp

theorem contact (dis : exclusive I) (hp : p∈I.side d)
    (cut : I.visible=left++p::right) (m : b∈mixed I left.getLast? p) :
    b∈I.side (!d) ∧ Ceiling (I.side (!d)) p (some b) := by
  obtain ⟨last,other⟩ := (mixed_iff _ _ _ _).mp m
  rw [Tangent.same_side dis hp] at other
  have adj := (prev_iff cut).mp last
  have own := (Swing.side_or (mem_upperChain.mpr adj.1)).resolve_left other
  refine ⟨own,adj.2.2.1,?_⟩
  intro z hz
  rw [←dual_eq_slope adj.2.2.1,←le_edgeHeight_iff]
  exact upperEdge_support adj _ (upperClosure_mono (Tangent.side_subset I (!d)) hz)

theorem seeded_holds (dis : exclusive I) (law : Law I f) (hp : p∈I.side d)
    (cut : I.visible=left++p::right) (m : b∈prior (seeded I f left p) p) :
    b∈I.side (!d) ∧ Ceiling (I.side (!d)) p (some b) := by
  rw [seeded_p cut] at m
  cases eq : prior f p with
  | none =>
    rw [eq] at m
    exact contact dis hp cut m
  | some x =>
    rw [eq] at m
    exact held dis law hp (show b∈prior f p by rw [eq];exact m)

theorem seeded_floor (dis : exclusive I) (law : Law I f) (hp : p∈I.side d)
    (cut : I.visible=left++p::right) (low : left.getLast?=some b) (own : b∈I.side (!d)) :
    prefixLen (I.side (!d)) b≤rank (seeded I f left p) p (I.side (!d)) := by
  have adj := (prev_iff cut).mp low
  have at_ : mixed I left.getLast? p=some b := by
    rw [mixed_iff,Tangent.same_side dis hp]
    exact ⟨low,fun h => distinct dis h own rfl⟩
  unfold rank
  cases eq : prior (seeded I f left p) p with
  | none => rw [seeded_p cut,at_] at eq;cases h : prior f p <;> simp [h] at eq
  | some x =>
    have ⟨hx,cap⟩ := seeded_holds dis law hp cut (show x∈prior (seeded I f left p) p from eq)
    exact prefix_mono (cap.excludes hx (mem_upperChain.mpr adj.1) own
      (mem_upperChain.mpr adj.2.1) adj.2.2.1)

end Zig.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
