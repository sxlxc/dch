module

public import DCH.Merger.Machine.ScanPivotNativeSplitCovered
import Mathlib.Tactic

/-! Left-to-right bridge tests for a report beginning with the opposing chain. The third handle always comes from a source-successor link. -/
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

namespace Zig.Forward
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def Passes (a x : Point) (next : Option Point) :=
  a.1<x.1 ∧ ∀z∈next, Scan.strictTurn a x z

def First (a x b : Point) :=
  if x.1<b.1 then ¬Scan.strictTurn a x b else Scan.strictTurn a b x

def More (a x : Point) (next : Option Point) :=
  ∃b∈next,First a x b

theorem cycle : Scan.strictTurn x y z ↔ Scan.strictTurn y z x := by
  unfold Scan.strictTurn
  constructor <;> intro h <;> linarith

def check : Small :=
  .seq (Tangent.pair 4 1 false) (.branch (.less 2 3) (.branch (.equal 7 0) yes (orientation false)) no)

theorem check_exec (a : Pair s loc x y) (pos : s.reg 7=Publish.encode loc edge)
    (base : ∀q∈edge,Tangent.At s.heap (loc q) q) :
    Tests check s (Passes x y edge) := by
  let m := Tangent.pairOut s x y false
  have read : (Tangent.pair 4 1 false).exec s=some m := Tangent.pair_exec a.a a.b a.left a.right (by decide) _
  have fixed : Fixed s m := Fixed.pair ..
  have cmp : (Comparison.less 2 3).target m=some (decide (x.1<y.1)) := rfl
  have st := a.keep fixed
  refine Tests.after (check_if cmp ?_ ?_) read fixed
  · intro lt
    have branch : (Comparison.equal 7 0).target m=some (decide (edge=none)) := by
      cases edge <;> simp [Comparison.target,fixed.cand,pos,st.nil_,Publish.encode]
    refine check_if branch (fun h => accept.weaken (by simp [Passes,h,lt])) ?_
    intro ne
    obtain ⟨v,rfl⟩ := Option.ne_none_iff_exists'.mp ne
    have args : March.Args m loc x v y := ⟨st.a,base _ rfl,st.b,st.left,fixed.cand.trans pos,st.right⟩
    exact (turn_exec args false).weaken (by simpa [Passes,lt] using (cycle (x:=v) (y:=x) (z:=y)))
  · intro lt
    exact (reject st.right).weaken (by simp [Passes,lt])

def rival : Small :=
  .seq (Tangent.pair 1 7 false)
    (.branch (.less 2 3) (.seq (orientation false) negate) (orientation true))

theorem rival_exec (a : March.Args s loc x q y) (nil_ : s.reg 0=.nil) :
    Tests rival s (First x y q) := by
  let m := Tangent.pairOut s y q false
  have read : (Tangent.pair 1 7 false).exec s=some m := Tangent.pair_exec a.c a.b a.right a.cur (by decide) _
  have fixed : Fixed s m := Fixed.pair ..
  have cmp : (Comparison.less 2 3).target m=some (decide (y.1<q.1)) := rfl
  have state := a.keep fixed
  refine Tests.after (check_if cmp ?_ ?_) read fixed
  · intro lt
    exact ((turn_exec state false).neg nil_ state.right).weaken
      (by simpa [First,lt] using not_congr (cycle (x:=q) (y:=x) (z:=y)))
  · intro lt
    exact (turn_exec state true).weaken (by simp [First,lt])

def decideMore : Small := .branch (.equal 7 0) no rival
theorem more_exec (a : Pair s loc x y) (pos : s.reg 7=Publish.encode loc edge)
    (base : ∀q∈edge,Tangent.At s.heap (loc q) q) :
    Tests decideMore s (More x y edge) := by
  have cmp : (Comparison.equal 7 0).target s=some (decide (edge=none)) := by
    rw [Comparison.target,pos,a.nil_]
    cases edge <;> simp [Publish.encode]
  refine check_if cmp (fun empty => (reject a.right).weaken (by simp [More,empty])) ?_
  intro ne
  obtain ⟨v,rfl⟩ := Option.ne_none_iff_exists'.mp ne
  have args : March.Args s loc x v y := ⟨a.a,base _ rfl,a.b,a.left,pos,a.right⟩
  exact (rival_exec args a.nil_).weaken (by simp [More])

end Zig.Forward

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
