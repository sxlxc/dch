module

public import DCH.Merger.Machine.ScanPivotNativeForwardSearch
import Mathlib.Tactic

/-! The local repair changes just the one mixed incoming edge. The other entries are already blank, including a same-source right guard. -/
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

variable {Z : List Point}

theorem same_run (dis : exclusive J) (cut : J.visible=left++W++right)
    (prior : ∀q∈left.getLast?,q∈J.side d) (same : ∀q∈W,q∈J.side d)
    (blank : Blank h loc W) : ∀q∈W,Mark.Correct h J loc q := by
  intro q hq
  obtain ⟨P,Q,eq⟩ := List.append_of_mem hq
  have pos : J.visible=(left++P)++q::(Q++right) := by simp [cut,eq]
  apply Mark.correct_cut pos
  rw [blank q hq]
  cases e : (left++P).getLast? with
  | none => rfl
  | some x =>
    have own : x∈J.side d := by
      by_cases empty : P=[]
      · exact prior x (by simpa [empty] using e)
      rw [List.getLast?_append_of_ne_nil _ empty] at e
      exact same _ (eq ▸ List.mem_append_left _ (List.mem_of_getLast? e))
    rw [advance_word dis (same q hq) own]
    rfl

theorem blank_after (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (off : exclusive I)
    (side : ∀q∈right.head?,q∈I.side d) :
    Blank w.heap loc (editedEnds I target_ right) := by
  intro q hq
  rcases List.mem_append.mp hq with report|guard_
  · obtain ⟨vis,ne⟩ := List.mem_filter.mp report
    exact snap.blank _ (upperVertices_subset _ (mem_upperChain.mp vis)) (of_decide_eq_true ne)
  have high : right.head?=some q := Option.mem_toList.mp guard_
  have prev := Glide.advance_guard snap.old high
  have cut : ∃tail,I.visible=(left++[p])++q::tail := by
    obtain ⟨tail,h⟩ := List.head?_eq_some_iff.mp high
    exact ⟨tail,by simp [snap.old,h]⟩
  obtain ⟨tail,ordered⟩ := cut
  obtain ⟨val,read,geom⟩ := snap.incoming q prev.1
  have empty : val=none := by
    apply Option.eq_none_iff_forall_not_mem.mpr
    intro x hit
    obtain ⟨adj,no⟩ := (geom x).mp hit
    have eq : p=x := by simpa using (prev_iff ordered).mpr adj
    rw [Tangent.same_side off (side _ high)] at no
    exact no (eq ▸ legal.present)
  rw [snap.keep q prev.1 (legal.survivors prev.1
    (fun eq => prev.2.ne' (congrArg Prod.fst eq))) 5 (.inr (.inl rfl)),read,empty]
  rfl

end Zig.Forward

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
