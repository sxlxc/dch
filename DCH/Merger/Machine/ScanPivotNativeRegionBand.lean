module

public import DCH.Merger.Machine.ScanPivotNativeAnchorAccounting
import Mathlib.Tactic

/-! Sibling vertices on the merged chain separate independent runs. A visible sibling can never be lost during an edit of the other side. -/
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

namespace Zig.Region
open March Memo Glide
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

variable {b u v : Point}

def Barrier (I : Inputs) (d : Bool) (a : Point) :=
  a∈I.side (!d) ∧ a∈I.visible

def Band (I : Inputs) (d : Bool) (x y : Point) :=
  ∀a,Barrier I d a → (a.1<x.1 ↔ a.1<y.1)

def Public (I : Inputs) (d : Bool) (x : Point) := x∈I.side d ∧ x∈I.visible

theorem Band.refl (x : Point) : Band I d x x := fun _ _ => Iff.rfl

theorem Band.symm (a : Band I d x y) : Band I d y x :=
  fun _ h => (a _ h).symm

theorem Band.trans (a : Band I d x y) (b : Band I d y z) : Band I d x z :=
  fun _ h => (a _ h).trans (b _ h)

theorem Band.middle (a : Band I d x y) (lo : x.1≤z.1) (hi : z.1≤y.1) :
    Band I d x z := fun _ h => ⟨fun l => l.trans_le lo,fun l => (a _ h).mpr (l.trans_le hi)⟩

theorem Band.upto (a : Band I d x y) (lt : x.1<z.1) (w : Barrier I d z) : y.1≤z.1 :=
  le_of_not_gt (fun h => lt.not_gt ((a _ w).mpr h))

theorem Barrier.keep (m : Barrier I d b) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) : Barrier target_ d b :=
  ⟨by rw [Solo.other_after];exact m.1,legal.survivors m.2 (fun h => away (h ▸ m.1))⟩

theorem Band.was (a : Band target_ d x y) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) : Band I d x y := fun _ h => a _ (h.keep legal away)

theorem Public.same (a : Public I d x) (b : Public I d y) (eq : x.1=y.1) : x=y :=
  upperVertex_x_injective (mem_upperChain.mp a.2) (mem_upperChain.mp b.2) eq

theorem Public.lower (a : Public I d x) (h : Barrier I d y) (dis : exclusive I) (le : x.1≤y.1) :
    x.1<y.1 :=
  le.lt_of_ne (fun eq => distinct dis a.1 h.1
    (upperVertex_x_injective (mem_upperChain.mp a.2) (mem_upperChain.mp h.2) eq))

structure Window (I : Inputs) (d : Bool) (left right : List Point) (p y : Point) : Prop where
  cut : I.visible=left++p::y::right
  high : y∈I.side d
  initial : ∀a∈left.getLast?, a∈I.side (!d)

theorem Window.prev (h : Window I d left right p y) :
    Adjacent (upperVertices I.points) p y :=
  (prev_iff (show I.visible=(left++[p])++y::right by simpa using h.cut)).mp (by simp)

theorem Window.pair (h : Window I d left right p y) (away : p∉I.side (!d)) :
    Band I d p y := by
  intro a barrier
  constructor
  · exact fun lt => lt.trans h.prev.2.2.1
  · intro lt
    have le := le_of_not_gt (fun gt => lt.not_ge
      (h.prev.2.2.2 _ (mem_upperChain.mp barrier.2) gt))
    exact le.lt_of_ne (fun eq => away ((upperVertex_x_injective
      (mem_upperChain.mp barrier.2) h.prev.1 eq) ▸ barrier.1))

theorem Window.minimum (h : Window I d left right p y) (m : Public I d u)
    (group : Band I d p u) : p.1≤u.1 := by
  have inc := upperChain_increasing I.points
  change List.Pairwise _ I.visible at inc
  have mem := m.2
  rw [h.cut] at inc mem
  rcases List.mem_append.mp mem with old|rest
  · obtain ⟨x,at_,le⟩ := Trim.last_ge old (List.pairwise_append.mp inc).1
    have wall : Barrier I d x := ⟨h.initial _ at_,mem_upperChain.mpr ((prev_iff h.cut).mp at_).1⟩
    exact False.elim (le.not_gt ((group _ wall).mp ((prev_iff h.cut).mp at_).2.2.1))
  rcases List.mem_cons.mp rest with rfl|later
  · exact le_rfl
  · exact ((List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 _ later).le

end Zig.Region

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
