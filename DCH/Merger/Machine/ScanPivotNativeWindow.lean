module

public import DCH.Merger.Machine.ScanPivotNativeFinalize
public import DCH.Merger.Machine.ReplaceContinuation
public import DCH.Merger.Machine.BridgeSparse
public import DCH.Merger.TieCut
import Mathlib.Tactic

/-! The stable old guard pair names the exact interval to be reported. Newly registered points have blank bridge fields and surviving visible rows keep their old public pointers. -/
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

def Clean (h : Storage) (I : Inputs) (loc : Point → ℕ) :=
  ∀q∈I.points,q∉I.visible → FingerTree.Code.read h (loc q) 5=some .nil

theorem points_of_ready (ready : Ready a I dir l r A B es) {q : Point} (hq : q∈I.points) :
    q∈(A++B).map Cell.point := by
  rw [List.map_append,ready.left,ready.right]
  exact List.mem_append.mpr ((Finset.mem_union.mp hq).imp List.mem_toFinset.mp List.mem_toFinset.mp)

theorem absent (ready : Ready a I dir l r A B es) (legal : LegalReplace I d p L)
    (gone : p∉L) (away : p∉I.side (!d)) : p∉(target_).points := by
  rw [←side_union _ d,Solo.other_after]
  exact fun h => (Finset.mem_union.mp h).elim
    (fun e => Tie.erased ready.legal legal gone (List.mem_toFinset.mp e))
    (fun e => away (List.mem_toFinset.mp e))

theorem was {q : Point} (in_ : q∈(target_).points) (missing : q∉L) :
    q∈I.points := by
  rw [←side_union _ d,Solo.other_after,Solo.side_after] at in_
  rw [←side_union _ d]
  apply Finset.mem_union.mpr
  rcases Finset.mem_union.mp in_ with mem | other
  · left
    suffices ∀x : List Point,q∈splice p L x → q∈x by
      exact List.mem_toFinset.mpr (this _ (List.mem_toFinset.mp mem))
    intro x
    induction x with
    | nil => simp [splice]
    | cons c xs ih =>
      by_cases eq : c=p <;> simp [splice,eq,missing] <;> tauto
  · exact .inr other

theorem no_prior (valid : I.Legal) (legal : LegalReplace I d p L)
    (gone : p∉L) {q : Point} (vis : q∈I.visible) : q∉L := by
  intro m
  have now := Tie.inserted valid legal gone m
  obtain ⟨_,_,cut⟩ := Tie.split valid legal gone
  exact cut.fresh _ m (Tie.existed legal vis now)

theorem align {I : Inputs} {start loc : Point → ℕ} (h : Storage)
    (carry : ∀q∈I.visible,loc q=start q) (old : Incoming h I start) : Incoming h I loc := by
  intro q hq
  obtain ⟨b,link,geom⟩ := old q hq
  refine ⟨b,?_,geom⟩
  rw [carry _ hq,link]
  cases b with
  | none => rfl
  | some b => rw [show Publish.encode loc (some b)=Word.ptr (loc b) from rfl,
      carry b (mem_upperChain.mpr ((geom b).mp rfl).1.1)];rfl

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
