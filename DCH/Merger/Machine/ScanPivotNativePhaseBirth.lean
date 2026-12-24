module

public import DCH.Merger.Machine.ScanPivotNativePhasePassage
import Mathlib.Tactic

/-! Every nonterminal contact passed on an isolated-run expansion either appears in the report or enters its supported interval. -/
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

theorem new_band (ok : J.Legal) (cut : J.visible=left++P++x::right)
    (own : x∈J.side d) (block : Block J d arc)
    (part : P++[x]⊆arc) (initial : ∀a∈left.getLast?,a∈J.side (!d))
    (m : Hidden J d z) (low : Live left.getLast? z) (hi : z.1<x.1) :
    Band J d x z := by
  have front : Initial J d P := by
    intro a ma old u mu lt
    exact block x (part (by simp)) own a (part (List.mem_append_left _ ma)) old
      (below cut ma) u (part (List.mem_append_left _ mu)) lt
  have ord := upperChain_increasing J.points
  change List.Pairwise _ J.visible at ord
  rw [cut] at ord
  obtain ⟨pre,tail,_⟩ := List.pairwise_append.mp ord
  intro a wall
  refine ⟨?_,fun lt => lt.trans hi⟩
  intro before
  have vis := wall.2
  rw [cut] at vis
  have within := (List.mem_append.mp vis).resolve_right (by
    intro h
    rcases List.mem_cons.mp h with rfl|later
    · exact before.false
    · exact before.asymm ((List.pairwise_cons.mp tail).1 _ later))
  rcases List.mem_append.mp within with old|active
  · obtain ⟨b,at_,le⟩ := Trim.last_ge old (List.pairwise_append.mp pre).1
    exact le.trans_lt (low _ at_)
  by_contra! ge
  exact m.2 (cut ▸ List.mem_append_left _ (List.mem_append_right _
    (reported ok cut initial front m.1 low active wall.1 ge)))

def Visit (J : Inputs) (d : Bool) (left arc : List Point) (credits : Finset Point) :=
  ∀P right x R, J.visible=left++P++x::right → x∈J.side d → P++[x]⊆arc →
    Head J (!d) x R → ∀z∈R,Live left.getLast? z → z∈credits ∨ z∈R.getLast?

theorem Visit.sub {S : Finset Point} (visit : Visit J d left arc S) (part : U⊆arc) :
    Visit J d left U S :=
  fun P right x R cut own sub => visit P right x R cut own (List.Subset.trans sub part)

theorem visit (e : Gap I d p L left right) (ok : I.Legal)
    (block : Block target_ d fresh_) :
    Visit target_ d left fresh_ (outer I d \ outer target_ d) := by
  have now : (target_).visible=left++fresh_++right :=
    JoinDelete.chain_splice e.missing e.legal.union_shrinks
      (fun _ n ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp n)) ne) e.cut
  intro P Q x R cut own part head_ z h low
  obtain ⟨_,eq⟩ := head_.part
  have ord := (BaseChain.of_canonical (e.legal.result.side_canonical (!d))).increasing
  rw [eq] at ord
  obtain ⟨a,at_,le⟩ := Trim.last_ge h (List.pairwise_append.mp ord).1
  have hit := head_.members (List.mem_of_getLast? at_)
  have side := head_.members h
  rcases le.eq_or_lt with tie|lt
  · exact Or.inr (by rw [upperVertex_x_injective (Region.member e.legal.result side)
      (Region.member e.legal.result hit) tie];exact at_)
  have cap := head_.cap
  rw [at_] at cap
  have hi := lt.trans cap.1
  have high : ∀u∈right.head?,z.1<u.1 := by
    intro u hu
    have prev := upperChain_increasing (target_).points
    change List.Pairwise _ (target_).visible at prev
    rw [now] at prev
    exact hi.trans ((List.pairwise_append.mp prev).2.2 _
      (List.mem_append_right _ (part (by simp))) _ (List.mem_of_mem_head? hu))
  refine Or.inl (Finset.mem_sdiff.mpr ⟨Opening.untouched e ok
    (by rw [←Solo.other_after I d p L];exact side) low high,?_⟩)
  intro active
  obtain ⟨m,no⟩ := mem_released.mp active
  have band := new_band e.legal.result cut own block part
    (by rw [Solo.other_after];exact e.initial) m low hi
  exact no ⟨x,a,⟨own,by simp [cut]⟩,band,hit,cap,lt⟩

end Zig.Phase

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
