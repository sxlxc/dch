module

public import DCH.Merger.Machine.ScanPivotNativeFenceAnchored
import Mathlib.Tactic

/-! Locate a guard whose left neighbors may have changed. For an unshielded interval the first still-larger source point becomes visible. -/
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

namespace Zig.Fence
open March Memo Trim Region Glide Turn Phase Bypass
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

theorem visible_of_fill (ok : J.Legal) (cut : J.visible=left++arc++u::right)
    (base : ∀a∈left.getLast?,a∈J.side g) (all_ : arc⊆J.side g)
    (own : u∈J.side g) (lo : Live left.getLast? z) (hi : z.1<u.1) :
    Visible J g z := by
  let A := (J.side g).toFinset.filter (fun q => z.1<q.1)
  have m : u∈A := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr own,hi⟩
  obtain ⟨x,hit,low⟩ := Finset.exists_min_image A Prod.fst ⟨u,m⟩
  obtain ⟨side,lt⟩ := Finset.mem_filter.mp hit
  have member_ := List.mem_toFinset.mp side
  refine ⟨x,⟨member_,?_⟩,lt,fun b hb gt => low _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hb,gt⟩)⟩
  rcases (low _ m).eq_or_lt with tie|earlier
  · obtain rfl := upperVertex_x_injective (member ok member_) (member ok own) tie
    exact cut ▸ List.mem_append_right _ List.mem_cons_self
  · have pos := fills ok cut base all_ own member_ (fun _ h => (lo _ h).trans lt) earlier
    exact cut ▸ List.mem_append_left _ (List.mem_append_right _ pos)

def Opened (J : Inputs) (d : Bool) (left arc right : List Point) :=
  Shield J d arc right ∨ ((∀b∈left.getLast?,b∈J.side (!d)) ∧ arc⊆J.side (!d))

namespace Loss

variable (e : Change I d p L left right)
include e

theorem previous (shield : u∈right → ∀v,Public target_ (!d) v → Band target_ (!d) v u → v∈right)
    (old : Public I (!d) u) (vis : Public target_ (!d) z) (lt : z.1<u.1) (near : Band target_ (!d) z u) :
    Public I (!d) z ∧ Band I (!d) z u := by
  have ne := visible_away e.off e.legal.present old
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
    · have rest := shield later _ vis near
      have low := (List.pairwise_cons.mp (List.pairwise_append.mp prev).2.1).1
      exact ⟨e.cut ▸ List.mem_append_right _ (List.mem_cons_of_mem _ rest),
        iff_of_true (low _ rest) (low _ later)⟩
  refine ⟨⟨own,part.1⟩,?_⟩
  intro a wall
  by_cases gone : a=p
  · exact gone ▸ part.2
  exact near a ⟨keep_side wall.1 gone,e.legal.survivors wall.2 gone⟩

theorem guard₀ (shield : u∈right → ∀v,Public target_ (!d) v → Band target_ (!d) v u → v∈right) (h : Guard I (!d) u) :
    Guard target_ (!d) u := by
  have ne := visible_away e.off e.legal.present h.1
  refine ⟨⟨keep_side h.1.1 ne,e.legal.survivors h.1.2 ne⟩,?_⟩
  rintro ⟨a,b,ma,mb,ab,bu,ga,gb⟩
  obtain ⟨x,first⟩ := previous e shield h.1 ma (ab.trans bu) ga
  obtain ⟨y,second⟩ := previous e shield h.1 mb bu gb
  exact h.2 ⟨_,_,x,y,ab,bu,first,second⟩

theorem visible (opened : Opened target_ d left fresh_ right)
    (h : Guard I (!d) u) (near : Band I (!d) u z) (lt : z.1<u.1)
    (lost : ¬Guard target_ (!d) u) : Visible target_ (!d) z := by
  rcases opened with protect|⟨base,all_⟩
  · exact (lost (e.guard protect h)).elim
  have no : ¬(u∈right → ∀v,Public target_ (!d) v → Band target_ (!d) v u → v∈right) :=
    fun valid => lost (guard₀ e valid h)
  push Not at no
  obtain ⟨later,v,shown,band,outside⟩ := no
  obtain ⟨P,Q,rfl⟩ := List.append_of_mem later
  have prior := upperChain_increasing I.points
  change List.Pairwise _ I.visible at prior
  rw [e.cut] at prior
  have high := (List.pairwise_cons.mp (List.pairwise_append.mp prior).2.1).1 u
    (List.mem_append_right _ List.mem_cons_self)
  have below := (near p ⟨by simpa using e.legal.present,e.legal.exposed⟩).mp high
  have pos : (target_).visible=left++(fresh_++P)++u::Q := by simpa using e.now
  refine visible_of_fill e.legal.result pos base ?_ (by rw [Solo.other_after];exact h.1.1)
    (fun _ h => (cmp prior (List.mem_of_mem_getLast? h) List.mem_cons_self).trans below) lt
  intro a ha
  rcases List.mem_append.mp ha with earlier|mid
  · exact all_ earlier
  have ord := upperChain_increasing (target_).points
  change List.Pairwise _ (target_).visible at ord
  rw [e.now] at ord
  have seen := shown.2
  rw [e.now] at seen
  have first := (List.mem_append.mp seen).resolve_right outside
  have lower := cmp ord first (List.mem_append_left _ mid)
  have upper := cmp (List.pairwise_append.mp ord).2.1 mid List.mem_cons_self
  have vis : a∈(target_).visible := e.now ▸ List.mem_append_right _ (List.mem_append_left _ mid)
  exact (Swing.side_or vis).resolve_left (fun m =>
    lower.asymm ((band a ⟨by simpa using m,vis⟩).mpr upper))

end Loss

end Zig.Fence

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
