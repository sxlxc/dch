module

public import DCH.Merger.Machine.ScanPivotNativePhaseActive
import Mathlib.Tactic

/-! Removing an isolated visible pivot leaves the dormant reserves in every other interval intact. -/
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

def Block (J : Inputs) (d : Bool) (arc : List Point) :=
  ∀x∈arc,x∈J.side d → ∀a∈arc,a∈J.side (!d) → a.1<x.1 →
    ∀u∈arc,u.1<a.1 → u∈J.side (!d)

namespace Opening

variable (e : Gap I d p L left right)
include e

theorem outer_sub (ok : I.Legal) : outer target_ d⊆outer I d := by
  intro z hz
  obtain ⟨m,n⟩ := mem_released.mp hz
  have prev := m.before e.legal e.away
  refine mem_released.mpr ⟨prev,?_⟩
  intro old
  have aside := e.far (old.needed ok prev)
  obtain ⟨u,x,vis,near,own,cap,lt⟩ := old
  have ne : u≠p := fun eq => aside (eq ▸ near)
  exact n ⟨u,x,⟨keep_side vis.1 ne,e.legal.survivors vis.2 ne⟩,e.unchanged near aside,
    by rw [Solo.other_after];exact own,cap.keep e.legal,lt⟩

theorem inner_sub (ok : I.Legal) (old : Law I f) (dis : exclusive target_) :
    inner target_ d (spliced f p L)⊆inner I d f := by
  intro z hz
  obtain ⟨m,n⟩ := mem_released.mp hz
  have prev := m.before e.legal e.away
  refine mem_released.mpr ⟨prev,?_⟩
  intro mark
  exact n (e.carried ok old dis ((marked_inside mark old e.off).needed ok prev) mark)

theorem untouched (ok : I.Legal) (own : z∈I.side (!d))
    (low : Live left.getLast? z) (high : ∀a∈right.head?,z.1<a.1) :
    z∈outer I d := by
  have near : Band I d p z := by
    intro a h
    have inc := upperChain_increasing I.points
    change List.Pairwise _ I.visible at inc
    have vis := h.2
    rw [e.cut] at vis inc
    obtain ⟨pre,post,join⟩ := List.pairwise_append.mp inc
    rcases List.mem_append.mp vis with before|rest
    · obtain ⟨b,at_,le⟩ := Trim.last_ge before pre
      exact iff_of_true (join _ before _ List.mem_cons_self) (le.trans_lt (low _ at_))
    rcases List.mem_cons.mp rest with rfl|later
    · exact False.elim (e.away h.1)
    obtain ⟨b,Q,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem later)
    have part := List.pairwise_cons.mp post
    have later_ : z.1<a.1 := by
      rcases List.mem_cons.mp later with rfl|r
      · exact high _ rfl
      · exact (high _ rfl).trans ((List.pairwise_cons.mp part.2).1 _ r)
    exact iff_of_false (part.1 _ later).not_gt later_.not_gt
  have hidden : Hidden I d z := by
    refine ⟨own,?_⟩
    intro seen
    have lo := across e.cut e.initial near
    rw [e.cut] at seen
    rcases List.mem_append.mp seen with prior|rest
    · have inc := upperChain_increasing I.points
      change List.Pairwise _ I.visible at inc
      rw [e.cut] at inc
      exact before_hidden lo (List.pairwise_append.mp inc).1 prior
    rcases List.mem_cons.mp rest with rfl|later
    · exact e.away own
    obtain ⟨b,Q,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem later)
    have inc := upperChain_increasing I.points
    change List.Pairwise _ I.visible at inc
    rw [e.cut] at inc
    rcases List.mem_cons.mp later with rfl|r
    · exact (high _ rfl).false
    · exact (high _ rfl).asymm ((List.pairwise_cons.mp
        (List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).2).1 _ r)
  exact mem_released.mpr ⟨hidden,fun h => e.far (h.needed ok hidden) near⟩

end Opening

end Zig.Phase

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
