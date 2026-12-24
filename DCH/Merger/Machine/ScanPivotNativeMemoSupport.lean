module

public import DCH.Merger.Machine.ScanPivotNativeTrimSequence
import Mathlib.Tactic

/-! A retained supporting line from the right visible endpoint into the other source excludes an entire suffix. Shrinking either input preserves it until one of its two handles disappears. -/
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

namespace Zig.Memo
open March Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool}

def Ceiling (H : List Point) (y : Point) (o : Option Point) : Prop :=
  match o with
  | none => ∀z∈upperClosure H.toFinset,y.1≤z.1
  | some x => x.1<y.1 ∧ ∀z∈upperClosure H.toFinset,dual y (edgeSlope x y)≤dual z (edgeSlope x y)

theorem Ceiling.shrink (cap : Ceiling P y edge)
    (sub : upperClosure Q.toFinset⊆upperClosure P.toFinset) : Ceiling Q y edge := by
  cases edge with
  | none => exact fun _ h => cap _ (sub h)
  | some x => exact ⟨cap.1,fun _ h => cap.2 _ (sub h)⟩

theorem all_right (none_ : ∀z∈P,y.1≤z.1) : Ceiling P y none := by
  rintro z ⟨v,_,member⟩
  have conv : Convex ℝ {q : Point | y.1≤q.1} := by
    intro a ha b hb u v hu hv sum
    change y.1≤u*a.1+v*b.1
    change y.1≤a.1 at ha
    change y.1≤b.1 at hb
    linarith [mul_le_mul_of_nonneg_left ha hu,mul_le_mul_of_nonneg_left hb hv,congrArg (fun t => t*y.1) sum]
  change (z.1,v) ∈ {q : Point | y.1≤q.1}
  exact convexHull_min (s:=(P.toFinset : Set Point)) (fun _ h => none_ _ (List.mem_toFinset.mp h)) conv member

theorem low_support (xy : x.1<y.1) (vis : y∈J.visible) (hx : x∈J.side g)
    (le : ∀z∈J.side g,z.1<y.1 → edgeSlope x y≤edgeSlope z y) :
    Ceiling (J.side g) y (some x) := by
  refine ⟨xy,dual_le_on_upperClosure ?_⟩
  intro z hz
  have mem := Tangent.side_subset _ _ (List.mem_toFinset.mpr (show z∈J.side g from List.mem_toFinset.mp hz))
  rcases lt_trichotomy z.1 y.1 with lt|eq|gt
  · exact (dual_le_left lt _).mpr (le _ (List.mem_toFinset.mp hz) lt)
  · have up : (y.1,z.2)∈upperClosure J.points := by
      rw [←eq];exact subset_upperClosure _ mem
    have top := upperVertex_top (mem_upperChain.mp vis) up
    unfold dual
    rw [eq];linarith
  · exact (dual_le_right gt _).mpr (upperVertex_slopes (mem_upperChain.mp vis)
      (Tangent.side_subset _ _ (List.mem_toFinset.mpr hx)) mem xy gt).le

theorem keep_side (member : x∈I.side g) (stay : x≠p) : x∈(target_).side g := by
  by_cases eq : g=d
  · subst g
    have step : (target_).side d=splice p L (I.side d) := by cases d <;>rfl
    rw [step];exact mem_splice_of_ne member stay
  · have step : (target_).side g=I.side g := by cases d <;> cases g <;> first | rfl | contradiction
    exact step ▸ member

theorem Ceiling.keep (cap : Ceiling (I.side g) y edge) (legal : LegalReplace I d p L) :
    Ceiling ((target_).side g) y edge := by
  by_cases eq : g=d
  · subst g;exact cap.shrink legal.shrinking
  · have step : (target_).side g=I.side g := by cases d <;> cases g <;> first | rfl | contradiction
    exact step ▸ cap

theorem Ceiling.excludes (cap : Ceiling (J.side g) y (some x))
    (hx : x∈J.side g) (vis : z∈J.visible) (hz : z∈J.side g) (hy : y∈J.visible)
    (lt : z.1<y.1) : z.1≤x.1 := by
  by_contra! above
  have hi := upperVertex_slopes (mem_upperChain.mp vis) (Tangent.side_subset _ _ (List.mem_toFinset.mpr hx))
    (upperVertices_subset _ (mem_upperChain.mp hy)) above lt
  have lower := (dual_le_left lt _).mp (cap.2 z (subset_upperClosure _ (List.mem_toFinset.mpr hz)))
  have eq := dual_eq_slope cap.1
  have upper := (dual_le_right above _).mp (eq.le.trans
    (cap.2 z (subset_upperClosure _ (List.mem_toFinset.mpr hz))))
  exact hi.not_ge (upper.trans lower)

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
