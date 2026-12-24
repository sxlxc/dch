module

public import DCH.Merger.Machine.ScanPivotNativeTurnEntrance
import Mathlib.Tactic

/-! A hidden sibling has passed the supporting contact of a visible point only in the interior of a run. -/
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

namespace Zig.Phase
open March Memo Trim Region Glide Turn
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def Hidden (I : Inputs) (d : Bool) (z : Point) := z∈I.side (!d) ∧ z∉I.visible

def Inside (I : Inputs) (d : Bool) (z : Point) :=
  ∃u x,Public I d u ∧ Band I d u z ∧ x∈I.side (!d) ∧
    Ceiling (I.side (!d)) u (some x) ∧ z.1<x.1

def released (I : Inputs) (d : Bool) (P : Point → Prop) :=
  (I.side (!d)).toFinset.filter (fun z => Hidden I d z ∧ ¬P z)

def outer (I : Inputs) (d : Bool) := released I d (Inside I d)
def inner (I : Inputs) (d : Bool) (f : Mate) := released I d (Marked I d f)

theorem mem_released {P : Point → Prop} :
    z∈released I d P ↔ Hidden I d z ∧ ¬P z :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h =>
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h.1.1,h⟩⟩

theorem Hidden.before (m : Hidden target_ d z) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) : Hidden I d z := by
  have own := m.1
  rw [Solo.other_after] at own
  exact ⟨own,fun h => m.2 (legal.survivors h (fun eq => away (eq ▸ own)))⟩

theorem Inside.needed (w : Inside I d z) (ok : I.Legal) (m : Hidden I d z) :
    Needed I d z := by
  obtain ⟨u,x,vis,near,own,cap,lt⟩ := w
  obtain ⟨left,right,cut⟩ := List.append_of_mem vis.2
  cases eq : left.getLast? with
  | none =>
    obtain rfl := List.getLast?_eq_none_iff.mp eq
    exact False.elim (cap.1.not_ge (at_start cut own))
  | some a =>
    have adj := (prev_iff cut).mp eq
    have seen : a∈I.visible := mem_upperChain.mpr adj.1
    have here : a∉I.side (!d) := fun h => (beyond_edge ok adj h m.1 own cap lt).not_gt
      ((near _ ⟨h,seen⟩).mp adj.2.2.1)
    have current : a∈I.side d := (Swing.side_or seen).resolve_right here
    have pair : Band I d a u := by
      intro b wall
      refine ⟨fun h => h.trans adj.2.2.1,?_⟩
      intro hi
      have le := le_of_not_gt (fun lt => hi.not_ge (adj.2.2.2 _ (mem_upperChain.mp wall.2) lt))
      exact le.lt_of_ne (fun tie => here ((upperVertex_x_injective
        (mem_upperChain.mp wall.2) adj.1 tie) ▸ wall.1))
    exact ⟨m.1,m.2,a,u,⟨current,seen⟩,vis,adj.2.2.1,pair.trans near,near⟩

theorem marked_inside (m : Marked I d f z) (law : Law I f) (off : exclusive I) :
    Inside I d z := by
  obtain ⟨u,h,near,lt⟩ := m
  unfold rank at lt
  cases eq : prior f u with
  | none => simp [eq] at lt
  | some x =>
    have less : prefixLen (I.side (!d)) z < prefixLen (I.side (!d)) x := by simpa [eq] using lt
    obtain ⟨side,cap⟩ := held off law h.1.1 eq
    exact ⟨u,x,h.1,near,side,cap,lt_of_not_ge (fun ge => less.not_ge (prefix_mono ge))⟩

end Zig.Phase

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
