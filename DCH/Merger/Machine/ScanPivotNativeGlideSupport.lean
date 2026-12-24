module

public import DCH.Merger.Machine.ScanPivotNativeMemoHistory
import Mathlib.Tactic

/-! Transport a tangent past a disappearing guard. If a live vertex p is left of its successor y, the former left contact at p is a lower bound on the new left contact at y. -/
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

namespace Zig.Glide
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

def prior (f : Mate) (y : Point) := (f y).filter (fun x => decide (x.1<y.1))

def cursor (f : Mate) (p y : Point) (H : List Point) :=
  prior f y <|> prior f p <|> H.head?

def prefixLen (H : List Point) (x : Point) :=
  (H.filter (fun z => decide (z.1<x.1))).length

def rank (f : Mate) (a : Point) (H : List Point) :=
  ((prior f a).map (prefixLen H)).getD 0

theorem rank_le : rank f y P≤P.length := by
  unfold rank prefixLen
  cases prior f y with
  | none => simp
  | some x => exact List.length_filter_le _ _

theorem asc (hit : x∈prior f p) : x∈f p ∧ x.1<p.1 := by
  cases eq : f p with
  | none => simp [prior,eq] at hit
  | some z =>
    simp [prior,eq,Option.filter] at hit
    exact ⟨congrArg some hit.2,hit.2 ▸ hit.1⟩

theorem held (dis : exclusive I) (m : Law I f) (hp : p∈I.side d) (hit : x∈prior f p) :
    x∈I.side (!d) ∧ Ceiling (I.side (!d)) p (some x) := by
  obtain ⟨pair,lt⟩ := asc hit
  obtain ⟨b,owner,c⟩ := m.cap _ (Tangent.side_subset _ _ (List.mem_toFinset.mpr hp)) _ pair lt.le
  have eq : b=(!d) := by rw [←Trim.unique_owner dis owner hp];simp
  subst b
  exact c.resolve_left (fun h => lt.ne (congrArg Prod.fst h.1))

structure Lower (H : List Point) (y x : Point) : Prop where
  member : x∈H
  below : x.1<y.1
  earlier : ∀z∈H,z.1<x.1 → edgeSlope x y≤edgeSlope z y

theorem old_lower (mx : x∈P) (cap : Ceiling P y (some x)) : Lower P y x :=
  ⟨mx,cap.1,fun _ h lt => (dual_le_left (lt.trans cap.1) _).mp
    (cap.2 _ (subset_upperClosure _ (List.mem_toFinset.mpr h)))⟩

theorem move_lower (mx : x∈I.side g) (cap : Ceiling (I.side g) p (some x))
    (hp : p∈I.visible) (hy : y∈I.visible) (step : p.1<y.1) :
    Lower (I.side g) y x ∧ ∀z∈I.side g,z.1<x.1 → edgeSlope x y<edgeSlope z y := by
  have xy := cap.1.trans step
  have line := upperVertex_slopes (mem_upperChain.mp hp) (Tangent.side_subset _ _ (List.mem_toFinset.mpr mx))
    (upperVertices_subset _ (mem_upperChain.mp hy)) cap.1 step
  have down : edgeSlope x y<edgeSlope x p := by
    rw [←dual_lt_right xy,dual_eq_slope cap.1,dual_lt_right step];exact line
  have strong (z) (hz : z∈I.side g) (lt : z.1<x.1) : edgeSlope x y<edgeSlope z y := by
    have bound := (dual_eq_slope cap.1).le.trans
      (cap.2 _ (subset_upperClosure _ (List.mem_toFinset.mpr hz)))
    rw [dual_le_left lt] at bound
    rw [←dual_lt_left (lt.trans xy),←dual_eq_slope xy,dual_lt_left lt]
    exact down.trans_le bound
  exact ⟨⟨mx,xy,fun _ h lt => (strong _ h lt).le⟩,strong⟩

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
