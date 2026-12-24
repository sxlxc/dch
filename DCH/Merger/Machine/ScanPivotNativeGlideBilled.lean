module

public import DCH.Merger.Machine.ScanPivotNativeGlideZone
import Mathlib.Tactic

/-! For an incoming bridge, all skipped opposite vertices except a possible tie fall behind the new exposed prefix. -/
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

namespace Zig.Glide
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

theorem crosses (path : Memo.Receipt I d p L f F skipped)
    (ok : I.Legal) (legal : LegalReplace I d p L) (law : Law I f)
    (away : p∉I.side (!d)) (dis : exclusive target_) (own : y∈I.side d)
    (cut : I.visible=left++p::y::right) (on : Memo.Active f y)
    (bridge : Crossing target_ d y) (pos : x=p ∨ x=y) :
    skipped.length+(FreshZone target_ d y).card≤(FreshZone I d x).card+1 := by
  have py := (advance_guard cut (show y∈(y::right).head? from rfl)).2
  have le : x.1≤y.1 := by rcases pos with rfl|rfl <;> simp [py.le]
  have part := new_subset legal away le
  have bound := path.bound
  rcases path with ⟨_,_,rfl⟩|⟨gone,U,V,P,Q,_,where_,plan⟩
  · have card := Finset.card_le_card part
    rw [List.length_nil];omega
  obtain ⟨rfl,rfl⟩ := same_position cut where_
  have stay : y≠p := fun eq => py.ne' (congrArg Prod.fst eq)
  have warm := active_after ok legal gone law dis away own stay on
  obtain ⟨P,head_,hits,low⟩ := survey_zone plan warm (keep_side own stay)
  refine bill bound.1 ?_ part ?_
  · intro z hz
    have mem := List.mem_toFinset.mp hz
    exact old_contains cut pos away (bound.2.1 mem) (low _ mem)
  · intro a ha out b hb live
    exact Option.some.inj
      ((head_boundary legal.result head_ bridge (hits ha) out).symm.trans
        (head_boundary legal.result head_ bridge (hits hb) live))

def Window (I : Inputs) (d : Bool) (p : Point) (L : List Point) (y : Point) :=
  Next I d p y ∧ (Screened I d p y ∨ Crossing (I.replace d p L) d y)

def potential (I : Inputs) (f : Mate) (d : Bool) (x : Point) :=
  credit I f d x + 320*(FreshZone I d x).card

theorem potential_cap : potential I f d x≤470*(I.side (!d)).length := by
  have cardinal : (FreshZone I d x).card≤(I.side (!d)).length :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (List.toFinset_card_le _)
  unfold potential credit
  omega

theorem Receipt.paid (path : Receipt I d p L f F j skipped)
    (ready : Ready a I dir l r A B es) (law : Law I f) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) (h : Window I d p L y) (pos : x=p ∨ x=y) :
    150*j+320*skipped.length+potential target_ F d y≤potential I f d x+320 := by
  obtain ⟨forward_,zero⟩ := path.warm ready law legal away dis h.1 pos
  obtain ⟨⟨own,left,right,cut⟩,rule⟩ := h
  unfold potential
  rcases rule with screen|bridge
  · have py := (advance_guard cut (show y∈(y::right).head? from rfl)).2
    have le : x.1≤y.1 := by rcases pos with rfl|rfl <;> simp [py.le]
    have cap := Finset.card_le_card (new_subset legal away le)
    rw [zero screen,List.length_nil];omega
  · obtain ⟨P,Q,M,where_,move,plan⟩ := path
    obtain ⟨rfl,rfl⟩ := same_position cut where_
    obtain ⟨mid,_,guard⟩ := move.sweep law ready.legal legal.present (was_exclusive away dis) cut
    have on := (guard y rfl own).1
    have bound := crosses plan ready.legal legal mid away dis own cut on bridge pos
    omega

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
