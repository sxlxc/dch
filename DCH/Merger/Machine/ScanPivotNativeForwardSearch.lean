module

public import DCH.Merger.Machine.ScanPivotNativeForwardAnswer
import Mathlib.Tactic

/-! The search terminates after at most one test for each hidden candidate or visible opposing point, including empty reports. -/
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

namespace Zig.Forward
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

variable {Z C : List Point}

theorem search_runs (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (dis : exclusive J) (site : Site J d b W Z C R)
    (at_ : Cursor s loc b (C++R)) : Answer d s loc b W Z C := by
  suffices ∀fuel,W.length+C.length≤fuel → Answer d s loc b W Z C from this _ le_rfl
  intro fuel
  induction fuel using Nat.strong_induction_on generalizing W C s b with
  | h fuel ih =>
    intro le
    have moved {x : Point} {Q P : List Point} (eq : C++R=x::Q)
        (cut : J.side d=P++x::Q) (good : Passes b x Q.head?) (long : W≠[]) :
        Answer d s loc b W Z C := by
      obtain ⟨y,W,rfl⟩ := List.exists_cons_of_ne_nil long
      have start : Cursor s loc b (x::Q) := eq ▸ at_
      obtain ⟨t,ev,held_,next⟩ := advance start st heap dis site cut good
      have low : W.length+C.length<fuel := by simp only [List.length_cons] at le;omega
      have tail := ih _ low (held_.heap.trans heap) site.advance (eq ▸ next) le_rfl
      exact Answer.before at_ ev held_ (by simp) (by simp) tail
    obtain ⟨P,cut⟩ := site.source
    cases C with
    | nil =>
      cases R with
      | nil =>
        obtain rfl := List.head?_eq_none_iff.mp site.head_eq.symm
        exact empty d at_
      | cons x R =>
        cases W with
        | nil =>
          obtain ⟨Z,rfl⟩ := List.head?_eq_some_iff.mp site.head_eq.symm
          exact found at_ st heap site
        | cons y W => exact moved rfl cut (site.success st.legal cut) (by simp)
    | cons x C =>
      by_cases good : Passes b x (C++R).head?
      · exact moved rfl cut good (by rintro rfl;exact site.failure st.legal cut good)
      obtain ⟨t,ev,held_,next⟩ := Cursor.reject (Q:=C++R) at_ st heap site.old cut good
      have low : W.length+C.length<fuel := by simp only [List.length_cons] at le;omega
      have tail := ih _ low (held_.heap.trans heap) site.reject next le_rfl
      exact Answer.before at_ ev held_ rfl (by simp) tail

end Zig.Forward

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
