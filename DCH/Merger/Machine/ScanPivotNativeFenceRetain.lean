module

public import DCH.Merger.Machine.ScanPivotNativeFenceOpening
import Mathlib.Tactic

/-! A fresh tangent cannot evict a later contact whose left endpoint lies strictly beyond the new guard. -/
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

namespace Sliding

variable (e : Region.Edit I d p L left right y)
include e

theorem retain (old : Law I f) (after : Law I (enroll f q y))
    (hit : enroll f q y y=some q) (low : q.1≤y.1)
    (a : Public I d u) (pair : x∈prior f u) (beyond : y.1<x.1) :
    spliced (enroll f q y) p L u=f u := by
  have yu := beyond.trans (asc pair).2
  have p_ne : u≠p := fun eq => (e.prev.2.2.1.trans yu).ne' (congrArg Prod.fst eq)
  have y_ne : u≠y := fun eq => yu.ne' (congrArg Prod.fst eq)
  have m := upperVertices_subset _ (mem_upperChain.mp a.2)
  have yh := upperVertices_subset _ (mem_upperChain.mp e.before_y.2)
  have qh := (after.close _ yh _ hit).1
  have own := (held e.prev_dis old a.1 pair).1
  have seen : f u=some x := (asc pair).1
  have xy : x≠y := Ne.symm (distinct e.prev_dis e.high own)
  have xp : x≠p := Ne.symm (distinct e.prev_dis e.legal.present own)
  have uq : u≠q := fun eq => (low.trans_lt yu).ne' (congrArg Prod.fst eq)
  have xq : x≠q := fun eq => (low.trans_lt beyond).ne' (congrArg Prod.fst eq)
  have u₁ := detach_keeps old qh seen uq xq
  have u₂ := detach_keeps (old.detach qh) yh u₁ y_ne xy
  have link : enroll f q y u=some x := by simp [enroll,uq,y_ne,u₂]
  have end_ := detach_keeps after (upperVertices_subset _ (mem_upperChain.mp e.legal.exposed)) link p_ne xp
  simp [spliced,fresh e.ok e.legal e.gone e.dis m,end_,seen]

theorem stays (old : Law I f)
    (path : Full.Receipt I d p L f F j skipped)
    (a : Public I d u) (pair : x∈prior f u) (beyond : y.1<x.1) :
    F u=f u := by
  obtain ⟨P,Q,M,j₁,j₂,eq,move,plan,rfl⟩ := path.same e.cut e.high e.away e.dis
  obtain ⟨rfl,rfl⟩ := same_position e.cut eq
  obtain ⟨mid,_,guards⟩ := move.sweep old e.ok e.legal.present e.prev_dis e.cut
  obtain ⟨on,_,_⟩ := guards y rfl e.high
  obtain ⟨_,U,V,P,Q,piece,cut,process⟩ := plan.resolve_left (fun m => e.gone m.1)
  obtain ⟨rfl,rfl⟩ := same_position e.cut cut
  have stay : y≠p := fun eq => (advance_guard e.cut (show y∈(y::right).head? from rfl)).2.ne'
    (congrArg Prod.fst eq)
  have hit := active_after e.ok e.legal e.gone mid e.dis e.away e.high stay on
  have eq := (process.traced (Trim.split_after piece) hit (keep_side e.high stay)).1
  subst F
  cases move with
  | still wrong => exact False.elim (wrong ⟨_,rfl,e.high⟩)
  | @glide z R _ at_ _ _ =>
    obtain rfl : y=z := Option.some.inj at_
    have loc : enroll f (target R y) y y=some (target R y) := by
      unfold enroll;split;exact congrArg some (by assumption);simp
    obtain ⟨v,link,le⟩ := on
    obtain rfl := Option.some.inj ((show _=some v from link).symm.trans loc)
    exact retain e old mid loc le a pair beyond

end Sliding

end Zig.Fence

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
