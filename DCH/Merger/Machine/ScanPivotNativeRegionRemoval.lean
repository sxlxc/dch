module

public import DCH.Merger.Machine.ScanPivotNativeRegionAlone
import Mathlib.Tactic

/-! An isolated-run disappearance retires its rows without increasing either part of the potential. -/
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

namespace Alone

variable (e : Alone I d p L left right)
include e

theorem nested (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_) :
    exposed target_ d⊆exposed I d := by
  intro z hz
  obtain ⟨own,hidden,u,v,a,b,lt,first,second⟩ := is_needed hz
  rw [Solo.other_after] at own
  apply Needed.mem
  exact ⟨own,fun m => hidden (legal.survivors m (fun eq => away (eq ▸ own))),_,_,
    e.previous legal dis a,e.previous legal dis b,lt,first.was legal away,second.was legal away⟩

theorem far (off : exclusive I) (need : Needed I d z) : ¬Band I d p z := by
  obtain ⟨_,_,u,v,a,b,lt,first,second⟩ := need
  intro same
  rw [e.isolated a (same.trans first.symm) off,e.isolated b (same.trans second.symm) off] at lt
  exact lt_irrefl _ lt

theorem guard_stays (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (h : Guard I d u) (ne : u≠p) : Guard target_ d u := by
  refine ⟨⟨keep_side h.1.1 ne,legal.survivors h.1.2 ne⟩,?_⟩
  rintro ⟨a,b,ma,mb,ab,bu,ga,gb⟩
  exact h.2 ⟨_,_,e.previous legal dis ma,e.previous legal dis mb,ab,bu,ga.was legal away,gb.was legal away⟩

theorem carried (ready : Ready a I dir l r A B es) (old : Law I f)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (need : Needed I d z) (h : Marked I d f z) : Marked target_ d (spliced f p L) z := by
  have off := was_exclusive away dis
  have outside := e.far off need
  obtain ⟨u,guard,near,lt⟩ := h
  have ne : u≠p := fun eq => outside (eq ▸ near)
  have pos : prior f u≠none := by
    intro none_
    simp [rank,none_] at lt
  obtain ⟨x,hit⟩ := Option.ne_none_iff_exists'.mp pos
  have link : f u=some x := (asc (show x∈prior f u from hit)).1
  have own := (held off old guard.1.1 hit).1
  have keep := detach_keeps old (upperVertices_subset _ (mem_upperChain.mp legal.exposed)) link ne
    (fun eq => away (eq ▸ own))
  have stable : spliced f p L u=f u := by
    have m := upperVertices_subset _ (mem_upperChain.mp guard.1.2)
    simp [spliced,fresh ready.legal legal e.gone dis m,keep,link]
  exact ⟨u,e.guard_stays legal away dis guard ne,
    e.unchanged legal (absent ready legal e.gone away) away near outside,by
    rw [Solo.other_after];simpa only [rank,prior,stable] using lt⟩

theorem paid (ready : Ready a I dir l r A B es) (old : Law I f)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (path_ : Anchor.Receipt I d p L f F j skipped) :
    150*j+320*skipped.length+potential target_ d F≤potential I d f := by
  obtain ⟨rfl,rfl,rfl⟩ := e.path (was_exclusive away dis) path_
  have sub := e.nested legal away dis
  have rem : unused target_ d (spliced f p L)⊆unused I d f := by
    intro z hz
    obtain ⟨m,n⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨sub m,fun old_ => n
      (e.carried ready old legal away dis (is_needed (sub m)) old_)⟩
  have gone := Finset.card_le_card sub
  have marked := Finset.card_le_card rem
  unfold potential
  rw [List.length_nil]
  omega

end Alone

end Zig.Region

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
