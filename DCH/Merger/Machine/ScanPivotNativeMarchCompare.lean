module

public import DCH.Merger.Machine.ScanPivotNativeMarchCode
import Mathlib.Tactic

/-! The column and orientation tests use only integer register indices fixed in the code. Ties at a collinear bridge are routed to the endpoint with the smaller x coordinate. -/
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

namespace March
variable {x y q : Point} {edge : Option Point}

def negate : Small := .branch (.equal 2 0) no yes

theorem Tests.neg {code : Small} {P : Prop} (run : Tests code s P)
    (nil_ : s.reg 0=.nil) (cur : s.reg 1=.ptr i) : Tests (.seq code negate) s (¬P) := by
  obtain ⟨t,go,f,r⟩ := run
  refine Tests.after ?_ go f
  have eq : (Comparison.equal 2 0).target t=some (decide P) := by
    simp [Comparison.target,f.preserved 0 (by decide),nil_,r]
  exact check_if eq (fun yes => (reject (f.right.trans cur)).weaken (by simpa using yes))
    (fun no => accept.weaken (by simpa using no))

def duel : Small :=
  .seq (Tangent.pair 7 4 false) (.branch (.less 2 3) (.seq (orientation false) negate) (orientation true))

theorem duel_exec (a : Args s loc x q y) (nil_ : s.reg 0=.nil) : Tests duel s (Beats x q y) := by
  let m := Tangent.pairOut s q x false
  have read : (Tangent.pair 7 4 false).exec s=some m := Tangent.pair_exec a.b a.a a.cur a.left (by decide) _
  have fixed : Fixed s m := Fixed.pair ..
  have cmp : (Comparison.less 2 3).target m=some (decide (q.1<x.1)) := rfl
  have state := a.keep fixed
  refine Tests.after (check_if cmp ?_ ?_) read fixed
  · intro lt
    exact ((turn_exec state false).neg nil_ state.right).weaken (by simp [Beats,lt])
  · intro lt
    exact (turn_exec state true).weaken (by simp [Beats,lt])

def low : Small := .seq (Tangent.pair 7 4 false) (.branch (.less 2 3) (orientation false) no)

theorem low_exec (a : Args s loc x q y) : Tests low s (Tangent.test y x q) := by
  let m := Tangent.pairOut s q x false
  have read : (Tangent.pair 7 4 false).exec s=some m := Tangent.pair_exec a.b a.a a.cur a.left (by decide) _
  have fixed : Fixed s m := Fixed.pair ..
  have cmp : (Comparison.less 2 3).target m=some (decide (q.1<x.1)) := rfl
  refine Tests.after (check_if cmp ?_ ?_) read fixed
  · intro lt
    exact (turn_exec (a.keep fixed) false).weaken (by simp [Tangent.test,lt])
  · intro lt
    exact (reject (fixed.right.trans a.right)).weaken (by simp [Tangent.test,lt])

structure Pair (s : Local) (loc : Point → ℕ) (x y : Point) : Prop where
  nil_ : s.reg 0=.nil
  left : s.reg 4=.ptr (loc x)
  right : s.reg 1=.ptr (loc y)
  a : Tangent.At s.heap (loc x) x
  b : Tangent.At s.heap (loc y) y

theorem Pair.keep {t : Local} (a : Pair s loc x y) (f : Fixed s t) : Pair t loc x y :=
  ⟨(f.preserved 0 (by decide)).trans a.nil_,(f.preserved 4 (by decide)).trans a.left,
    f.right.trans a.right,f.heap ▸ a.a,f.heap ▸ a.b⟩

def compareGuard : Small :=
  .seq (Tangent.pair 4 1 false) (.branch (.less 2 3) (.branch (.equal 7 0) yes low) no)

theorem guard_exec (a : Pair s loc x y) (pos : s.reg 7=Publish.encode loc edge)
    (base : ∀q∈edge,Tangent.At s.heap (loc q) q) :
    Tests compareGuard s (x.1<y.1 ∧ ∀z∈edge,Tangent.test y x z) := by
  let m := Tangent.pairOut s x y false
  have read : (Tangent.pair 4 1 false).exec s=some m := Tangent.pair_exec a.a a.b a.left a.right (by decide) _
  have fixed : Fixed s m := Fixed.pair ..
  have cmp : (Comparison.less 2 3).target m=some (decide (x.1<y.1)) := rfl
  have st := a.keep fixed
  refine Tests.after (check_if cmp ?_ ?_) read fixed
  · intro lt
    have branch : (Comparison.equal 7 0).target m=some (decide (edge=none)) := by
      cases edge <;> simp [Comparison.target,fixed.cand,pos,st.nil_,Publish.encode]
    refine check_if branch (fun h => accept.weaken (by simp [h,lt])) ?_
    intro ne
    obtain ⟨v,rfl⟩ := Option.ne_none_iff_exists'.mp ne
    have args : Args m loc x v y := ⟨st.a,base _ rfl,st.b,st.left,fixed.cand.trans pos,st.right⟩
    exact (low_exec args).weaken (by simp [lt])
  · intro lt
    exact (reject st.right).weaken (by simp [lt])

end March

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
