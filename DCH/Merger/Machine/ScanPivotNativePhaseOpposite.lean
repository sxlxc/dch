module

public import DCH.Merger.Machine.ScanPivotNativePhaseChange
import Mathlib.Tactic

/-! Opposite-side barriers can discharge old support positions. Their reserve can grow only by the actual inserted packet. -/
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

theorem visible_away (off : exclusive I) (own : p∈I.side d) (vis : Public I (!d) u) : u≠p :=
  Ne.symm (distinct off own vis.1)

theorem not_public (near : Band I (!d) u z)
    (own : x∈I.side d) (lt : z.1<x.1) (hi : x.1<u.1) : x∉I.visible :=
  fun seen => lt.asymm ((near x ⟨by simpa using own,seen⟩).mp hi)

namespace Change

variable (e : Change I d p L left right)
include e

theorem old_hidden (m : Hidden target_ (!d) z) (new_ : z∉L) : Hidden I (!d) z := by
  have now := m.1
  rw [Bool.not_not] at now
  have ne : z≠p := fun eq => Tie.erased e.ok e.legal e.gone (eq ▸ now)
  rw [Solo.side_after] at now
  have old := (List.mem_append.mp (Anchor.splice_bounds.2 now)).resolve_right new_
  exact ⟨by simpa using old,fun h => m.2 (e.legal.survivors h ne)⟩

theorem same (m : Public I (!d) u) (past : Hidden I (!d) z)
    (now : Hidden target_ (!d) z) (band : Band I (!d) u z) :
    Band target_ (!d) u z := by
  intro a wall
  have own := wall.1
  rw [Bool.not_not] at own
  by_cases old : a∈I.visible
  · exact band a ⟨by rw [Bool.not_not];exact Tie.existed e.legal old own,old⟩
  have new_ : a∈fresh_ := List.mem_filter.mpr ⟨wall.2,decide_eq_true old⟩
  rw [e.public_order m new_,e.hidden_order past now new_ own]
  exact band p ⟨by rw [Bool.not_not];exact e.legal.present,e.legal.exposed⟩

theorem persistent (past : Hidden I (!d) z) (now : Hidden target_ (!d) z)
    (old : Inside I (!d) z) : Inside target_ (!d) z := by
  obtain ⟨u,x,vis,near,own,cap,lt⟩ := old
  have side : x∈I.side d := by simpa using own
  have ne := visible_away e.off e.legal.present vis
  have diff : x≠p := fun eq => not_public near side lt cap.1 (eq ▸ e.legal.exposed)
  exact ⟨u,x,⟨keep_side vis.1 ne,e.legal.survivors vis.2 ne⟩,e.same vis past now near,
    keep_side own diff,cap.keep e.legal,lt⟩

theorem outer_bound : (outer target_ (!d)).card≤(outer I (!d)).card+L.length := by
  have sub : outer target_ (!d)⊆outer I (!d)∪L.toFinset := by
    intro z hz
    by_cases fresh : z∈L
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr fresh)
    obtain ⟨m,n⟩ := mem_released.mp hz
    have prev := e.old_hidden m fresh
    exact Finset.mem_union_left _ (mem_released.mpr ⟨prev,fun old => n (e.persistent prev m old)⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (List.toFinset_card_le _) _))

end Change

end Zig.Phase

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
