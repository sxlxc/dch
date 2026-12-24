module

public import DCH.Merger.Machine.ScanPivotNativePhaseInside
import Mathlib.Tactic

/-! When a replacement reports a sibling prefix, every sibling swept up to a new public barrier is in the report. -/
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

def Initial (I : Inputs) (d : Bool) (arc : List Point) :=
  ∀x∈arc, x∈I.side (!d) → ∀y∈arc,y.1<x.1 → y∈I.side (!d)

theorem reported (ok : J.Legal) (cut : J.visible=left++arc++right)
    (start_ : ∀a∈left.getLast?,a∈J.side (!d)) (front : Initial J d arc)
    (m : z∈J.side (!d)) (low : Live left.getLast? z) (here : x∈arc)
    (own : x∈J.side (!d)) (le : z.1≤x.1) : z∈arc := by
  rcases le.eq_or_lt with tie|lt
  · exact upperVertex_x_injective (member ok own) (member ok m) tie.symm ▸ here
  obtain ⟨P,Q,rfl⟩ := List.append_of_mem here
  have now : J.visible=left++P++x::(Q++right) := by simpa using cut
  have all_ : P⊆J.side (!d) := by
    intro y hy
    exact front _ here own _ (List.mem_append_left _ hy) (below now hy)
  exact List.mem_append_left _ (fills ok now start_ all_ own m low lt)

theorem across (cut : I.visible=left++p::right)
    (start_ : ∀a∈left.getLast?,a∈I.side (!d)) (same : Band I d p z) :
    Live left.getLast? z := by
  intro a ha
  have adj := (prev_iff cut).mp ha
  exact (same _ ⟨start_ _ ha,mem_upperChain.mpr adj.1⟩).mp adj.2.2.1

namespace Slide

variable (e : Region.Edit I d p L left right y) (front : Initial (I.replace d p L) d (I.report (I.replace d p L)))
include e front

theorem free (m : Hidden target_ d z) (same : Band I d p z) : Band target_ d y z := by
  intro a wall
  by_cases old : a∈I.visible
  · have band := (e.pair e.away).symm.trans same
    exact band _ ⟨by rw [←Solo.other_after I d p L];exact wall.1,old⟩
  have here : a∈fresh_ := List.mem_filter.mpr ⟨wall.2,decide_eq_true old⟩
  have low := across e.cut e.initial same
  have le : a.1<z.1 := by
    by_contra! hi
    have now : z∈fresh_ := reported e.legal.result e.after
      (by rw [Solo.other_after];exact e.initial) front m.1 low here wall.1 hi
    exact m.2 (List.mem_filter.mp now).1
  exact iff_of_true (e.upper List.mem_cons_self here).1 le

theorem steady (m : Hidden target_ d z) (vis : Public I d u)
    (near : Band I d u z) (ne : u≠p) : Band target_ d u z := by
  by_cases same : Band I d p z
  · have group := same.trans near.symm
    have le := e.minimum vis group
    have lo := le.lt_of_ne (fun id => ne (vis.same e.before_p id.symm))
    have hi := e.prev.2.2.2 _ (mem_upperChain.mp vis.2) lo
    have pair : Band target_ d u y := by
      intro a wall
      refine ⟨fun _ => ?_,fun lt => lt.trans_le hi⟩
      by_cases old : a∈I.visible
      · have before : Barrier I d a := ⟨by rw [←Solo.other_after I d p L];exact wall.1,old⟩
        exact ((group.symm.trans (e.pair e.away)) a before).mp (by assumption)
      have here : a∈fresh_ := List.mem_filter.mpr ⟨wall.2,decide_eq_true old⟩
      exact (e.upper List.mem_cons_self here).1
    exact pair.trans (free e front m same)
  exact e.unchanged_band near same

end Slide

end Zig.Phase

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
