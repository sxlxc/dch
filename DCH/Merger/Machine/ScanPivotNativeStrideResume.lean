module

public import DCH.Merger.Machine.ScanPivotNativeStrideLower
import Mathlib.Tactic

/-! Every retained earlier guard finances a forward jump and the subsequent backward repair. The second sweep sees a subset of its former unblocked opposing interval. -/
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

namespace Zig.Stride
open March Memo Trim Glide Region Anchor Relay
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet new_ : Wallet}

variable {o o' : Spot}

theorem subset (le : u.1≤y.1) : FreshZone I d y⊆FreshZone I d u := by
  intro z m
  obtain ⟨own,no⟩ := Finset.mem_filter.mp m
  refine Finset.mem_filter.mpr ⟨own,?_⟩
  rintro ⟨a,aa,vis,ge,lt⟩
  exact no ⟨a,aa,vis,ge,lt.trans_le le⟩

theorem Receipt.follow (path : Receipt I d p L f wallet F new_ j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=left++p::y::right) (h : Swing.Eligible I d p L y) :
    ∃x,new_ d=some (y,x) ∧ F y=some x := by
  obtain ⟨_,_,M,_,_,pos,mv,saved,plan,_⟩ := path
  obtain ⟨rfl,rfl⟩ := same_position cut pos
  have mid := (mv.active (valid.law old) valid ready.legal legal.present (was_exclusive away dis) cut).1
  cases saved with
  | end_ wrong => exact False.elim (wrong ⟨_,rfl,h.1⟩)
  | @next z x at_ _ hit le =>
    obtain rfl : y=z := Option.some.inj at_
    have eq := (plan.warm ready legal mid away dis h ⟨x,hit,le⟩ (Or.inl rfl)).1
    exact ⟨x,by simp [renew],eq.trans hit⟩


theorem Receipt.resume (path : Receipt I d p L f wallet F new_ j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=left++p::y::right) (h : Swing.Eligible I d p L y)
    (hit : wallet d=some (u,x)) (le : u.1≤y.1) :
    Tracked new_ d (.vertex y) ∧
      150*j+320*skipped.length+Anchor.potential target_ (revive F new_ d) d (.vertex y)≤
        Anchor.potential I (revive f wallet d) d (.vertex u)+470 := by
  obtain ⟨v,link,done_⟩ := path.follow ready old valid legal away dis cut h
  obtain ⟨_,_,M,_,_,pos,mv,_,plan,rfl⟩ := path
  obtain ⟨rfl,rfl⟩ := same_position cut pos
  have off := was_exclusive away dis
  obtain ⟨mid,_,on⟩ := mv.active (valid.law old) valid ready.legal legal.present off cut
  have rank_ := mv.lower (valid.law old) valid ready.legal legal.present off cut h.1 hit le
  obtain ⟨eq,up,down⟩ := plan.warm ready legal mid away dis h (on y rfl h.1) (Or.inr rfl)
  have hold : revive F new_ d y=M y := (revive_at link).trans (done_.symm.trans eq)
  have after : rank (revive F new_ d) y ((target_).side (!d))=rank M y (I.side (!d)) := by
    simp only [rank,prior,hold,Solo.other_after]
  have zone := Finset.card_le_card (subset (I:=I) (d:=d) le)
  have limit : rank M y (I.side (!d))≤(I.side (!d)).length := rank_le
  constructor
  · intro z id
    obtain rfl := Spot.vertex.inj id
    exact ⟨_,link⟩
  · simp only [Anchor.potential,Anchor.saved,reduceCtorEq,↓reduceIte,Swing.Both.potential,Glide.credit]
    rw [after,Solo.other_after]
    omega

end Zig.Stride

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
