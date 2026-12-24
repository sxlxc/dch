module

public import DCH.Merger.Machine.ScanPivotNativePhaseOpposite
import Mathlib.Tactic

/-! A surviving right barrier or a final replacement barrier prevents two neighboring opposite runs from coalescing. -/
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

def Shield (J : Inputs) (d : Bool) (arc right : List Point) :=
  (∃y∈right.head?,y∈J.side d) ∨ (∃a∈arc.getLast?,a∈J.side d)

theorem behind (cut : J.visible=left++arc++right) (dis : exclusive J)
    (protect : Shield J d arc right) (old : Public J (!d) u)
    (in_ : u∈right) (vis : Public J (!d) z) (same : Band J (!d) z u) : z∈right := by
  have ord := upperChain_increasing J.points
  change List.Pairwise _ J.visible at ord
  rw [cut] at ord
  have present := vis.2
  rw [cut] at present
  refine (List.mem_append.mp present).resolve_left ?_
  intro earlier
  rcases protect with ⟨y,at_,own⟩|⟨a,at_,own⟩
  · have high := (head_le (List.pairwise_append.mp ord).2.1 at_ in_).resolve_left
      (distinct dis own old.1)
    have m := List.mem_of_mem_head? at_
    have gate : Barrier J (!d) y := ⟨by simpa using own,cut ▸ List.mem_append_right _ m⟩
    exact (cmp ord earlier m).asymm ((same _ gate).mpr high)
  · have m := List.mem_append_right left (List.mem_of_mem_getLast? at_)
    have gate : Barrier J (!d) a := ⟨by simpa using own,cut ▸ List.mem_append_left _ m⟩
    have high := cmp ord m in_
    obtain ⟨b,atB,le⟩ := Trim.last_ge earlier (List.pairwise_append.mp ord).1
    have last : (left++arc).getLast?=some a := by
      obtain ⟨Q,rfl⟩ := List.getLast?_eq_some_iff.mp at_
      simp
    obtain rfl := Option.some.inj (atB.symm.trans last)
    exact le.not_gt ((same _ gate).mpr high)


namespace Change

variable (e : Change I d p L left right)
include e

theorem previous (protect : Shield target_ d fresh_ right)
    (old : Public I (!d) u) (vis : Public target_ (!d) z) (lt : z.1<u.1) (near : Band target_ (!d) z u) :
    Public I (!d) z ∧ Band I (!d) z u := by
  have ne := visible_away e.off e.legal.present old
  have stay : Public target_ (!d) u := ⟨keep_side old.1 ne,e.legal.survivors old.2 ne⟩
  have own : z∈I.side (!d) := by rw [←Solo.other_after I d p L];exact vis.1
  have prev := upperChain_increasing I.points
  change List.Pairwise _ I.visible at prev
  rw [e.cut] at prev
  have part : z∈I.visible ∧ (p.1<z.1 ↔ p.1<u.1) := by
    rcases before_ e.cut old.2 ne with earlier|later
    · have ord := upperChain_increasing (target_).points
      change List.Pairwise _ (target_).visible at ord
      rw [e.now,List.append_assoc] at ord
      have shown := vis.2
      rw [e.now,List.append_assoc] at shown
      have pre := (List.mem_append.mp shown).resolve_right
        (fun m => lt.asymm (cmp ord earlier m))
      exact ⟨e.cut ▸ List.mem_append_left _ pre,iff_of_false
        (cmp prev pre List.mem_cons_self).not_gt (cmp prev earlier List.mem_cons_self).not_gt⟩
    · have rest := behind e.now e.dis protect stay later vis near
      have low := (List.pairwise_cons.mp (List.pairwise_append.mp prev).2.1).1
      exact ⟨e.cut ▸ List.mem_append_right _ (List.mem_cons_of_mem _ rest),
        iff_of_true (low _ rest) (low _ later)⟩
  refine ⟨⟨own,part.1⟩,?_⟩
  intro a wall
  by_cases gone : a=p
  · exact gone ▸ part.2
  exact near a ⟨keep_side wall.1 gone,e.legal.survivors wall.2 gone⟩

theorem guard (protect : Shield target_ d fresh_ right) (h : Guard I (!d) u) :
    Guard target_ (!d) u := by
  have ne := visible_away e.off e.legal.present h.1
  refine ⟨⟨keep_side h.1.1 ne,e.legal.survivors h.1.2 ne⟩,?_⟩
  rintro ⟨a,b,ma,mb,ab,bu,ga,gb⟩
  obtain ⟨x,first⟩ := e.previous protect h.1 ma (ab.trans bu) ga
  obtain ⟨y,second⟩ := e.previous protect h.1 mb bu gb
  exact h.2 ⟨_,_,x,y,ab,bu,first,second⟩

end Change

end Zig.Phase

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
