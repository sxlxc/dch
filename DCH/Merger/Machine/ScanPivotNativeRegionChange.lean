module

public import DCH.Merger.Machine.ScanPivotNativeRegionRetention
import Mathlib.Tactic

/-! Extract every rank change, support and trace payment from the actual machine receipt. No assumption on caches in unrelated runs is required. -/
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

variable {b u v : Point} {M : Mate} {j₁ j₂ : ℕ}

def floorRank (I : Inputs) (d : Bool) (left : List Point) (p y : Point) (f : Mate) :=
  max (rank (Anchor.seeded I f left p) p (I.side (!d))) (rank f y (I.side (!d)))

structure Shift (I : Inputs) (d : Bool) (p : Point) (L left : List Point) (y : Point)
    (f F : Mate) (j : ℕ) : Prop where
  before : Law I f
  after : Law (I.replace d p L) F
  stable : ∀u,Public I d u → ¬Band I d p u → ∀x∈prior f u,F u=f u
  up : j+floorRank I d left p y f≤rank F y (I.side (!d))

namespace Edit

variable (e : Edit I d p L left right y)
include e

theorem shift (ready : Ready a I dir l r A B es) (old : Law I f) (after : Law target_ F)
    (h : Swing.Eligible I d p L y)
    (receipt_ : Anchor.Receipt I d p L f F j skipped) :
    ∃j₁ j₂,j=j₁+j₂ ∧ Shift I d p L left y f F j₁ ∧
      j₂+(exposed target_ d).card≤(exposed I d).card+1 ∧
      skipped.length+(exposed target_ d).card≤(exposed I d).card+1 := by
  obtain ⟨P,Q,M,j₁,j₂,eq,move,plan,rfl⟩ := receipt_
  obtain ⟨rfl,rfl⟩ := same_position e.cut eq
  obtain ⟨mid,_,guards⟩ := move.sweep old e.ok e.legal.present e.prev_dis e.cut
  obtain ⟨on,starting,ending⟩ := guards y rfl e.high
  obtain ⟨same,up,down⟩ := plan.warm ready e.legal mid e.away e.dis h on (Or.inl rfl)
  have settled := e.retired
  refine ⟨j₁,j₂,rfl,⟨old,after,?_,?_⟩,by omega,by omega⟩
  · obtain ⟨_,U,V,P,Q,piece,cut,process⟩ := plan.resolve_left (fun m => e.gone m.1)
    obtain ⟨rfl,rfl⟩ := same_position e.cut cut
    have stay : y≠p := fun eq => e.prev.2.2.1.ne' (congrArg Prod.fst eq)
    have hit := active_after e.ok e.legal e.gone mid e.dis e.away e.high stay on
    have eq := (process.traced (Trim.split_after piece) hit e.high_y.1).1
    subst F
    cases move with
    | still wrong => exact False.elim (wrong ⟨_,rfl,e.high⟩)
    | @glide z R _ at_ _ _ =>
      obtain rfl : y=z := Option.some.inj at_
      have loc : enroll f (target R y) y y=some (target R y) := by
        unfold enroll;split;exact congrArg some (by assumption);simp
      obtain ⟨x,link,le⟩ := on
      obtain rfl := Option.some.inj ((show _=some x from link).symm.trans loc)
      exact fun _ member off _ visible => e.stable old mid loc le member off visible
  · have final : rank F y (I.side (!d))=rank M y (I.side (!d)) := by
      simp only [rank,prior,same]
    rw [final]
    unfold floorRank
    omega

end Edit

end Zig.Region

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
