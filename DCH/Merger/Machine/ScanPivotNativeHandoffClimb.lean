module

public import DCH.Merger.Machine.ScanPivotNativeHandoffLimit
import Mathlib.Tactic

/-! The physical forward walk starts at the old predecessor and takes at most packet length plus four advances. Its endpoint is precisely a certified contact for the opposite bank. -/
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

namespace Zig.Handoff
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

theorem lower_splice (I : Inputs) (d : Bool) (p : Point) (L : List Point) :
    prefixLen (I.side d) u≤prefixLen ((I.replace d p L).side d) u+1 := by
  have contained (P : List Point) : prefixLen P u≤prefixLen (splice p L P) u+1 := by
    induction P with
    | nil => simp [prefixLen]
    | cons q P ih =>
      by_cases eq : q=p
      · subst q
        by_cases lt : p.1<u.1 <;> simp [splice,prefixLen,lt] at *; omega
      · by_cases lt : q.1<u.1 <;> simp [splice,eq,prefixLen,lt] at * <;> omega
  rw [Solo.side_after]
  exact contained _

theorem endpoint (climb : Climb J d y u R j) : ∃x,R.getLast?=some x := by
  induction climb with
  | stop => exact ⟨_,List.getLast?_concat⟩
  | step _ _ _ ih => exact ih

theorem Exit.climb_bound (h : Exit I d p u y) (legal : LegalReplace I d p L) (ok : I.Legal)
    (path : Climb target_ d y u R j) :
    j≤L.length+4 ∧ Head target_ d y R ∧
      j+prefixLen ((target_).side d) u=prefixLen ((target_).side d) (target R y) := by
  obtain ⟨head_,fee⟩ := path.support (h.after legal).2.2 legal.result (h.lower legal)
  obtain ⟨x,last⟩ := endpoint path
  have eq : target R y=x := by simp [target,last]
  have cap := head_.cap
  rw [last] at cap
  have mx := head_.members (List.mem_of_getLast? last)
  have high := h.limit legal ok cap mx
  have low := lower_splice (u:=u) I d p L
  have upper : prefixLen ((target_).side d) x≤prefixLen (I.side d) x+L.length := by
    rw [Solo.side_after]
    exact Back.prefix_add
  have pivot_ := h.pivot ok legal.present
  obtain ⟨tail,cut⟩ := head_.part
  obtain ⟨P,rfl⟩ := List.getLast?_eq_some_iff.mp last
  have count : prefixLen ((target_).side d) x=P.length :=
    before_eq (Q:=(target_).side d) (R:=tail) (by simpa using cut)
      (BaseChain.of_canonical (legal.result.side_canonical d)).increasing
  simp only [List.length_append,List.length_singleton] at fee
  rw [eq]
  exact ⟨by omega,head_,by omega⟩

theorem Exit.valid (h : Exit I d p u y) (legal : LegalReplace I d p L) (ok : I.Legal)
    (path : Climb target_ d y u R j) :
    Relay.Valid target_ (renew empty (!d) y (target R y)) := by
  have head_ := (h.climb_bound legal ok path).2.1
  have vy := (h.after legal).2
  intro g z q eq
  by_cases side : g=(!d)
  · subst g
    obtain ⟨rfl,rfl⟩ : y=z ∧ target R y=q := by simpa [renew] using eq
    refine ⟨vy,head_.directed vy.1,?_⟩
    obtain ⟨x,last⟩ := endpoint path
    have id : target R y=x := by simp [target,last]
    rw [id]
    exact Tangent.side_subset _ d (List.mem_toFinset.mpr (head_.members (List.mem_of_getLast? last)))
  · simp [renew,side,empty] at eq

end Zig.Handoff

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
