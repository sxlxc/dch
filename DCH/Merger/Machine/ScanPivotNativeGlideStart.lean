module

public import DCH.Merger.Machine.ScanPivotNativeGlideSupport
import Mathlib.Tactic

/-! A tangent cached at a deleted vertex is a lower bound on the next tangent. -/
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

theorem before_eq (eq : Q=P++x::R) (ord : Q.Pairwise (fun a b => a.1<b.1)) :
    prefixLen Q x=P.length := by
  subst Q
  obtain ⟨_,tail_,sep⟩ := List.pairwise_append.mp ord
  have first : P.filter (fun z => decide (z.1<x.1))=P := by
    exact List.filter_eq_self.mpr (fun z h => decide_eq_true (sep z h _ List.mem_cons_self))
  have last : R.filter (fun z => decide (z.1<x.1))=[] := by
    exact List.filter_eq_nil_iff.mpr (fun z h => by simp [(List.pairwise_cons.mp tail_).1 _ h |>.le])
  simp [prefixLen,first,last]

theorem prefix_mono (lt : x.1≤y.1) : prefixLen P x≤prefixLen P y :=
  by
    induction P with
    | nil => exact le_rfl
    | cons z P ih =>
      by_cases l : z.1<x.1
      · simpa [prefixLen,l,l.trans_le lt] using ih
      by_cases r : z.1<y.1
      · simpa [prefixLen,l,r] using Nat.le_succ_of_le ih
      · simpa [prefixLen,l,r] using ih

structure Start (H : List Point) (f : Mate) (p y : Point) : Prop where
  initial : (cursor f p y H = H.head? ∧ prior f p=none ∧ prior f y=none) ∨
    ∃x,cursor f p y H=some x ∧ Lower H y x ∧
      rank f p H≤prefixLen H x ∧ rank f y H≤prefixLen H x

theorem initial_cursor (dis : exclusive I) (m : Law I f) (hp : p∈I.side d) (hy : y∈I.side d)
    (vp : p∈I.visible) (vy : y∈I.visible) (step : p.1<y.1) :
    Start (I.side (!d)) f p y := by
  constructor
  cases eq : prior f y with
  | none =>
    cases prev : prior f p with
    | none => left;exact ⟨by simp [cursor,eq,prev],rfl,rfl⟩
    | some x =>
      have ⟨mx,sup⟩ := held dis m hp (show x∈prior f p from prev)
      right
      exact ⟨x,by simp [cursor,eq,prev],(move_lower mx sup vp vy step).1,
        by simp [rank,prev],by simp [rank,eq]⟩
  | some z =>
    have ⟨mz,below⟩ := held dis m hy (show z∈prior f y from eq)
    right
    refine ⟨z,by simp [cursor,eq],old_lower mz below,?_,by simp [rank,eq]⟩
    cases prev : prior f p with
    | none => simp [rank,prev]
    | some x =>
      have ⟨mx,sup⟩ := held dis m hp (show x∈prior f p from prev)
      obtain ⟨low,strong⟩ := move_lower mx sup vp vy step
      simp only [rank,prev,Option.map_some,Option.getD_some]
      exact prefix_mono (le_of_not_gt (fun lt =>
        (strong _ mz lt).not_ge ((dual_le_left low.below _).mp
          (below.2 x (subset_upperClosure _ (List.mem_toFinset.mpr mx))))))

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
