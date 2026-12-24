module

public import DCH.Merger.Machine.ScanPivotNativeTurnGap
import Mathlib.Tactic

/-! Only references incident to the retired point disappear. References in separate active intervals stay valid. -/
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

namespace Zig.Turn
open March Memo Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point}

open Region Glide
variable {u v : Point}
namespace Gap

variable (e : Gap I d p L left right)
include e

theorem far (need : Needed I d z) : ¬Band I d p z := by
  obtain ⟨_,_,u,v,a,b,lt,first,second⟩ := need
  intro same
  rw [e.solo a (same.trans first.symm),e.solo b (same.trans second.symm)] at lt
  exact lt_irrefl _ lt

theorem guard_stays (h : Guard I d u) (ne : u≠p) : Guard target_ d u := by
  refine ⟨⟨keep_side h.1.1 ne,e.legal.survivors h.1.2 ne⟩,?_⟩
  rintro ⟨a,b,ma,mb,ab,bu,ga,gb⟩
  have x := ga.was e.legal e.away
  have y := gb.was e.legal e.away
  exact h.2 ⟨_,_,e.previous ma (fun n => ne (e.solo h.1 (n.trans x))),
    e.previous mb (fun n => ne (e.solo h.1 (n.trans y))),ab,bu,x,y⟩

theorem unchanged (h : Band I d u z) (far : ¬Band I d p z) : Band target_ d u z := by
  intro a wall
  by_cases old : a∈I.visible
  · exact h _ ⟨by rw [←Solo.other_after I d p L];exact wall.1,old⟩
  have same := e.near (List.mem_filter.mpr ⟨wall.2,decide_eq_true old⟩)
  constructor
  · intro lo
    by_contra! hi
    exact far (same.trans (h.symm.middle hi lo.le).symm)
  · intro lo
    by_contra! hi
    exact far (same.trans ((h.middle hi lo.le).symm.trans h))

theorem carried (ok : I.Legal) (old : Law I f) (dis : exclusive target_)
    (need : Needed I d z) (h : Marked I d f z) : Marked target_ d (spliced f p L) z := by
  have outside := e.far need
  obtain ⟨u,guard,near,lt⟩ := h
  have ne : u≠p := fun eq => outside (eq ▸ near)
  have pos : prior f u≠none := by
    intro none_
    simp [rank,none_] at lt
  obtain ⟨x,hit⟩ := Option.ne_none_iff_exists'.mp pos
  have link : f u=some x := (asc (show x∈prior f u from hit)).1
  have own := (held e.off old guard.1.1 hit).1
  have keep := detach_keeps old (upperVertices_subset _ (mem_upperChain.mp e.legal.exposed)) link ne
    (fun eq => e.away (eq ▸ own))
  have stable : spliced f p L u=f u := by
    have m := upperVertices_subset _ (mem_upperChain.mp guard.1.2)
    simp [spliced,fresh ok e.legal e.gone dis m,keep,link]
  exact ⟨u,e.guard_stays guard ne,e.unchanged near outside,by
    rw [Solo.other_after];simpa only [rank,prior,stable] using lt⟩

theorem nonincrease (single : Single I d p L) (ok : I.Legal) (old : Law I f) (dis : exclusive target_) :
    potential target_ d (spliced f p L)≤potential I d f := by
  have rem : unused target_ d (spliced f p L)⊆unused I d f := by
    intro z hz
    obtain ⟨m,n⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨e.nested single m,fun old_ => n
      (e.carried ok old dis (is_needed (e.nested single m)) old_)⟩
  have gone := Finset.card_le_card (e.nested single)
  have marked := Finset.card_le_card rem
  unfold Region.potential
  omega

end Gap

end Zig.Turn

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
