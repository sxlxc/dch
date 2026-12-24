module

public import DCH.Merger.Machine.ScanPivotNativeMemoSupport
import Mathlib.Tactic

/-! The first accepted predecessor reaches a supporting contact. A failed predecessor comparison permits a single backward step in the other source. -/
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

def Best (P : List Point) (y : Point) (edge : Option Point) : Prop :=
  match edge with
  | none => ∀z∈P,y.1≤z.1
  | some x => x∈P ∧ x.1<y.1 ∧ ∀z∈P,z.1<y.1 → edgeSlope x y≤edgeSlope z y

theorem Best.support (vis : y∈J.visible) (b : Best (J.side g) y edge) :
    Ceiling (J.side g) y edge := by
  cases edge with
  | none => exact all_right b
  | some x => exact low_support b.2.1 vis b.1 b.2.2

theorem fail_of_bad (site : Slice J [] arc right g (P++[x]) Q y)
    (reject : ¬ Good none P.getLast? x y) (xy : x.1<y.1) :
    ∃z∈P, z.1<y.1 ∧ edgeSlope z y≤edgeSlope x y := by
  have bad : ¬∀z∈P.getLast?, Scan.strictTurn z x y := fun h => reject ⟨xy,by simp,h⟩
  push Not at bad
  obtain ⟨z,last,fail⟩ := bad
  have hz := List.mem_of_mem_getLast? last
  have zx := (List.pairwise_append.mp site.increasing).2.2 _ hz _ List.mem_cons_self
  refine ⟨z,hz,zx.trans xy,?_⟩
  rw [←dual_le_right (zx.trans xy),←dual_eq_slope xy]
  rw [dual_le_right zx]
  exact (div_le_div_iff₀ (sub_pos.mpr zx) (sub_pos.mpr xy)).mpr fail

theorem Best.extend (b : Best P y edge) (site : Slice J [] arc right g (P++[x]) Q y)
    (reject : ¬ Good none P.getLast? x y) :
    Best (P++[x]) y edge := by
  cases edge with
  | none =>
    intro z hz
    rcases List.mem_append.mp hz with old|last
    · exact b _ old
    obtain rfl := List.mem_singleton.mp last
    by_contra! lt
    obtain ⟨u,hu,low,_⟩ := fail_of_bad site reject lt
    exact low.not_ge (b _ hu)
  | some q =>
    refine ⟨List.mem_append_left _ b.1,b.2.1,?_⟩
    intro z hz zy
    rcases List.mem_append.mp hz with old|last
    · exact b.2.2 _ old zy
    obtain rfl := List.mem_singleton.mp last
    obtain ⟨u,hu,low,le⟩ := fail_of_bad site reject zy
    exact (b.2.2 _ hu low).trans le

theorem Best.pass (site : Slice J [] arc right g (P++[x]) Q y)
    (good : Good none P.getLast? x y) : Best (P++[x]) y (some x) := by
  refine ⟨by simp,good.1,?_⟩
  intro z hz zy
  rcases List.mem_append.mp hz with old|last
  · obtain ⟨prev,known,le⟩ := last_ge old (List.pairwise_append.mp site.increasing).1
    have prior := List.mem_of_getLast? known
    have zx := (List.pairwise_append.mp site.increasing).2.2 _ old _ List.mem_cons_self
    have px := (List.pairwise_append.mp site.increasing).2.2 _ prior _ List.mem_cons_self
    have good_ : Scan.strictTurn z x y := by
      have check := good.2.2 _ known
      rcases le.eq_or_lt with eq|lt
      · have hv (q : Point) (hq : q∈P) : q∈upperVertices (J.side g).toFinset := by
          apply mem_upperChain.mp
          rw [←site.ok.side_canonical]
          exact site.candidates _ (List.mem_append_left _ hq)
        exact upperVertex_x_injective (hv _ prior) (hv _ old) eq.symm ▸ check
      · have hv : prev∈upperVertices (J.side g).toFinset := by
          apply mem_upperChain.mp
          rw [←site.ok.side_canonical]
          exact site.candidates _ (List.mem_append_left _ prior)
        exact cross lt px good.1 (turn hv (List.mem_toFinset.mpr (site.candidates _ (List.mem_append_left _ old)))
          (List.mem_toFinset.mpr (site.candidates _ (by simp))) lt px) check
    rw [←dual_le_left zy,←dual_eq_slope good.1,dual_le_left zx]
    exact ((div_lt_div_iff₀ (sub_pos.mpr good.1) (sub_pos.mpr zx)).mpr good_).le
  · simp [List.mem_singleton.mp last]

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
