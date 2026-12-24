module

public import DCH.Merger.Machine.ScanPivotNativeRegionOpen
import Mathlib.Tactic

/-! Isolated-run deletions leave contacts in all remaining active intervals intact. -/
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

structure Alone (I : Inputs) (d : Bool) (p : Point) (L left right : List Point) : Prop where
  cut : I.visible=left++p::right
  initial : ∀a∈left.getLast?, a∈I.side (!d)
  final_ : ∀a∈right.head?, a∈I.side (!d)
  gone : p∉L
  sibling : I.report (I.replace d p L) ⊆ I.side (!d)

namespace Alone

variable (e : Alone I d p L left right)
include e

theorem path (off : exclusive I) (path_ : Anchor.Receipt I d p L f F j skipped) :
    F=spliced f p L ∧ j=0 ∧ skipped=[] := by
  obtain ⟨P,Q,M,j₁,j₂,cut,move,plan,rfl⟩ := path_
  obtain ⟨rfl,rfl⟩ := same_position e.cut cut
  cases move with
  | glide at_ side _ => exact False.elim (distinct off side (e.final_ _ at_) rfl)
  | still =>
    obtain ⟨_,U,V,P,Q,_,cut,process⟩ := plan.resolve_left (fun m => e.gone m.1)
    obtain ⟨rfl,rfl⟩ := same_position e.cut cut
    rw [Nat.zero_add]
    apply no_sweep process <;> rw [Solo.other_after]
    · exact e.initial
    · exact e.final_
    · exact e.sibling

theorem isolated (m : Public I d u) (group : Band I d p u) (off : exclusive I) : u=p := by
  have inc := upperChain_increasing I.points
  change List.Pairwise _ I.visible at inc
  have mem := m.2
  rw [e.cut] at inc mem
  rcases List.mem_append.mp mem with old|rest
  · obtain ⟨x,at_,le⟩ := Trim.last_ge old (List.pairwise_append.mp inc).1
    have wall : Barrier I d x := ⟨e.initial _ at_,mem_upperChain.mpr ((prev_iff e.cut).mp at_).1⟩
    exact False.elim (le.not_gt ((group _ wall).mp ((prev_iff e.cut).mp at_).2.2.1))
  rcases List.mem_cons.mp rest with eq|later
  · exact eq
  obtain ⟨x,Q,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem later)
  have wall : Barrier I d x := ⟨e.final_ _ rfl,by simp [e.cut]⟩
  have part := List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1
  have lt := part.1 x List.mem_cons_self
  have le : x.1≤u.1 := by
    rcases List.mem_cons.mp later with rfl|high
    · exact le_rfl
    · exact ((List.pairwise_cons.mp part.2).1 _ high).le
  have hi := le.lt_of_ne (fun eq => distinct off m.1 wall.1
    (upperVertex_x_injective (mem_upperChain.mp m.2) (mem_upperChain.mp wall.2) eq.symm))
  exact False.elim (lt.asymm ((group _ wall).mpr hi))

theorem previous (legal : LegalReplace I d p L) (dis : exclusive target_)
    (a : Public target_ d u) : Public I d u := by
  have seen : u∈I.visible := by
    by_contra no
    have own := e.sibling (List.mem_filter.mpr ⟨a.2,decide_eq_true no⟩)
    exact distinct dis a.1 (by rw [Solo.other_after];exact own) rfl
  exact ⟨Tie.existed legal seen a.1,seen⟩

theorem unchanged (legal : LegalReplace I d p L) (missing : p∉(target_).points)
    (away : p∉I.side (!d)) (h : Band I d u z) (far : ¬Band I d p z) : Band target_ d u z := by
  intro a wall
  by_cases old : a∈I.visible
  · exact h _ ⟨by rw [←Solo.other_after I d p L];exact wall.1,old⟩
  have same : Band I d p a := by
    have now : (target_).visible=left++fresh_++right :=
      JoinDelete.chain_splice missing legal.union_shrinks
        (fun _ m ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp m)) ne) e.cut
    have ord := upperChain_increasing (target_).points
    change List.Pairwise _ (target_).visible at ord
    rw [now] at ord
    have prev := upperChain_increasing I.points
    change List.Pairwise _ I.visible at prev
    rw [e.cut] at prev
    have fresh : a∈fresh_ := List.mem_filter.mpr ⟨wall.2,decide_eq_true old⟩
    intro b prior
    have mem := prior.2
    rw [e.cut] at mem
    rcases List.mem_append.mp mem with start_|rest
    · exact iff_of_true ((List.pairwise_append.mp prev).2.2 _ start_ _ List.mem_cons_self)
        ((List.pairwise_append.mp (List.pairwise_append.mp ord).1).2.2 _ start_ _ fresh)
    rcases List.mem_cons.mp rest with rfl|later
    · exact False.elim (away prior.1)
    exact iff_of_false ((List.pairwise_cons.mp (List.pairwise_append.mp prev).2.1).1 _ later).not_gt
      ((List.pairwise_append.mp ord).2.2 _ (List.mem_append_right _ fresh) _ later).not_gt
  constructor
  · intro lo
    by_contra! hi
    exact far (same.trans (h.symm.middle hi lo.le).symm)
  · intro lo
    by_contra! hi
    exact far (same.trans ((h.middle hi lo.le).symm.trans h))

end Alone

end Zig.Region

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
