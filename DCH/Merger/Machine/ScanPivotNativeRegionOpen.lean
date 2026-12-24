module

public import DCH.Merger.Machine.ScanPivotNativeRegionHistory
import Mathlib.Tactic

/-! When an isolated point disappears without exposing another edited point, every intervening opposing candidate is now visible. -/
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

theorem at_start (cut : J.visible=y::right) (m : z∈J.side g) : y.1≤z.1 := by
  have prev : Publish.Previous (upperVertices J.points) y none :=
    Publish.previous_of_cut (pre:=[]) cut
  have in_ := subset_upperClosure J.points (Tangent.side_subset _ _ (List.mem_toFinset.mpr m))
  obtain ⟨⟨a,ha,hax⟩,_⟩ := (Overlay.closure_iff_roof.mp in_).1
  exact (prev a (mem_upperChain.mp ha)).trans hax

theorem member (ok : J.Legal) (m : z∈J.side g) :
    z∈upperVertices (J.side g).toFinset := by
  apply mem_upperChain.mp;rw [←ok.side_canonical];exact m

theorem no_gap (ok : J.Legal) (adj : Adjacent (upperVertices J.points) x y)
    (a : x∈J.side g) (b : y∈J.side g) (m : z∈J.side g) (low : x.1<z.1) (hi : z.1<y.1) :
    False := by
  have bound := adjacent_persists adj (upperClosure_mono (Tangent.side_subset J g))
    (List.mem_toFinset.mpr a) (List.mem_toFinset.mpr b)
  exact hi.not_ge (bound.2.2.2 _ (member ok m) low)

theorem fills (ok : J.Legal) (cut : J.visible=left++arc++y::right)
    (start_ : ∀a∈left.getLast?,a∈J.side g) (own : arc⊆J.side g) (high : y∈J.side g)
    (m : z∈J.side g) (low : Live left.getLast? z) (hi : z.1<y.1) : z∈arc := by
  induction arc using List.reverseRecOn generalizing y right with
  | nil =>
    rw [List.append_nil] at cut
    cases eq : left.getLast? with
    | none =>
      obtain rfl := List.getLast?_eq_none_iff.mp eq
      exact (hi.not_ge (at_start cut m)).elim
    | some a =>
      exact (no_gap ok ((prev_iff cut).mp eq) (start_ _ eq) high m (low _ eq) hi).elim
  | append_singleton arc x ih =>
    have mx := own (show x∈arc++[x] by simp)
    rcases lt_trichotomy z.1 x.1 with lt|eq|gt
    · exact List.mem_append_left _ (ih (right:=y::right) (by simpa using cut)
        (fun _ h => own (List.mem_append_left _ h)) mx lt)
    · have id := upperVertex_x_injective (member ok m) (member ok mx) eq
      simp [id]
    · exact (no_gap ok ((prev_iff cut).mp (by simp)) mx high m gt hi).elim

theorem no_sweep (survey : Swing.Survey J d U L V left arc right f F j skipped)
    (firstGuard : ∀a∈left.getLast?,a∈J.side (!d)) (lastGuard : ∀a∈right.head?,a∈J.side (!d))
    (own : arc⊆J.side (!d)) :
    F=f ∧ j=0 ∧ skipped=[] := by
  cases survey with
  | empty => exact ⟨rfl,rfl,rfl⟩
  | @search window rest g Q z P T cold_ bad j F top part sub seed choice shift walk =>
    have edge : z∈arc++right.head?.toList := part ▸ List.mem_append_right _ List.mem_cons_self
    have sibling : z∈J.side (!d) := (List.mem_append.mp edge).elim (@own _)
      (fun m => lastGuard _ (Option.mem_toList.mp m))
    have same : g=d := by simpa using Trim.unique_owner seed.site.dis seed.site.own_y sibling
    subst g
    cases choice with
    | consult wrong _ => contradiction
    | direct _ =>
      cases shift with
      | stay on _ _ => exact False.elim (on.1 rfl)
      | slide on _ _ _ _ _ => exact False.elim (on.1 rfl)
      | off =>
        refine ⟨rfl,rfl,?_⟩
        rw [List.nil_append]
        exact List.filter_eq_nil_iff.mpr (fun x hx m => by
          have seen := (List.takeWhile_prefix _).subset hx
          have side := of_decide_eq_true m
          have inQ := (List.mem_append.mp (walk.ledger.members seen)).resolve_left (fun h =>
            distinct seed.site.dis (seed.site.candidates _ h) side rfl)
          obtain ⟨_,cut⟩ := seed.site.own
          have ord := (BaseChain.of_canonical (seed.site.ok.side_canonical (!d))).increasing
          rw [cut] at ord
          have hi := (List.pairwise_append.mp ord).2.2 _ inQ _ List.mem_cons_self
          exact walk.ledger.excluded x seen (fills walk.site.ok walk.site.cut firstGuard
            (fun _ h => own (sub h)) sibling side (walk.ledger.low _ seen) hi))

end Zig.Region

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
