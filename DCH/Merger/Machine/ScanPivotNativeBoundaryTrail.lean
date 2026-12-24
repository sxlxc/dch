module

public import DCH.Merger.Machine.ScanPivotNativeHandoffAccounting
import Mathlib.Tactic

/-! If all reported points belong to the other input, a scan started there cannot switch sources. -/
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

namespace Zig.Boundary
open March Memo Trim Glide Region Anchor Relay Handoff
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

theorem narrow (path : Trail J left arc right g P Q y skipped)
    (alone : ∀q∈arc,q∉J.side g) : skipped⊆J.side g := by
  induction path with
  | stop => simp
  | skip site _ _ _ ih =>
    exact List.cons_subset.mpr ⟨site.candidates _ (by simp),ih alone⟩
  | @exchange _ _ _ _ _ x _ _ site => exact False.elim (alone x (by simp) (site.candidates _ (by simp)))
  | advance _ _ _ _ _ ih =>
    exact ih (fun q h => alone _ (List.mem_append_left _ h))

def Pure (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  ∀q∈I.report (I.replace d p L),q∉(I.replace d p L).side d

theorem pure_survey (path : Swing.Survey J d U L V left arc right f F j skipped)
    (pure_ : ∀q∈arc,q∉J.side d) (high : ∀q∈right.head?,q∉J.side d) :
    j=0 ∧ skipped=[] := by
  cases path with
  | empty => exact ⟨rfl,rfl⟩
  | @search window rest g Q z P T cold_ bad j F top part sub seed choice shift walk =>
    have active : z∉J.side d := by
      have mem : z∈arc++right.head?.toList := by rw [part];simp
      rcases List.mem_append.mp mem with m|m
      · exact pure_ _ m
      · exact high _ (by simpa using m)
    have same : g=d := by
      by_contra neq
      have id : (!g)=d := by cases g <;> cases d <;> first |rfl|contradiction
      exact active (id ▸ seed.site.own_y)
    subst g
    cases choice with
    | consult wrong _ => contradiction
    | direct _ =>
      cases shift with
      | stay on _ _ => exact False.elim (on.1 rfl)
      | slide on _ _ _ _ _ => exact False.elim (on.1 rfl)
      | off =>
        refine ⟨rfl,?_⟩
        rw [List.nil_append,List.eq_nil_iff_forall_not_mem]
        intro q hit
        have own := narrow walk (fun _ h => pure_ _ (sub h))
          ((List.takeWhile_prefix _).subset (List.mem_filter.mp hit).1)
        exact distinct seed.site.dis own (of_decide_eq_true (List.mem_filter.mp hit).2) rfl

end Zig.Boundary

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
