module

public import DCH.Merger.Machine.ScanPivotNativeSwingTransfer
import Mathlib.Tactic

/-! The native gate reads four pointer tests. It accepts exactly the eligible incoming guard configurations. -/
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

namespace Zig.Swing
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

def membership (src : Fin 10) (d : Bool) : Small :=
  .seq (load src (SharedHandle.side d) 3) (.branch (.equal 3 0) no yes)

def enabled (d : Bool) : Small :=
  .branch (.equal 4 0) no (.branch (.equal 5 0) no
    (.seq (membership 1 d) (.branch (.equal 2 0) (membership 5 (!d)) .skip)))

theorem membership_exec {src : Fin 10} (d : Bool)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (vis : x∈J.visible) (at_ : s.reg src=.ptr (loc x))
    (zero : s.reg 0=.nil) (right_ : s.reg 1=.ptr i) :
    Tests (membership src d) s (x∈J.side d) := by
  obtain ⟨tag,read,mark⟩ := Mark.members st x vis d
  let b := s.put 3 tag
  have first : (load src (SharedHandle.side d) 3).exec s=some b := load_exec at_ (heap ▸ read)
  have fixed : Fixed s b := by
    refine ⟨⟨rfl,?_⟩,rfl,rfl⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> rfl
  have check : (Comparison.equal 3 0).target b=some (decide (tag=.nil)) := by
    simp [b,Comparison.target,Store.put,zero]
  exact Tests.after (check_if check (fun e =>
    (reject (fixed.right.trans right_)).weaken (by simp [←mark,e]))
    (fun ne => accept.weaken (by simp [←mark,ne]))) first fixed

theorem enabled_exec (d : Bool) (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (site : Slice J left arc right g P Q y) (arg : Zig.Args s loc left P y) :
    Tests (enabled d) s (Enabled J d g left P) := by
  have empty : (Comparison.equal 4 0).target s=some (decide (P=[])) := by
    rw [Comparison.target,arg.cand,arg.zero]
    cases P using List.reverseRecOn <;> simp [Publish.encode]
  have absent : (Comparison.equal 5 0).target s=some (decide (left.getLast?=none)) := by
    rw [Comparison.target,arg.base,arg.zero]
    cases left.getLast? <;> simp [Publish.encode]
  refine check_if empty (fun h => (reject arg.cur).weaken (by simp [Enabled,h])) ?_
  intro present
  refine check_if absent (fun h => (reject arg.cur).weaken (by simp [Enabled,h])) ?_
  intro live
  obtain ⟨b,low⟩ := Option.ne_none_iff_exists'.mp live
  have ptr : s.reg 5=.ptr (loc b) := by rw [arg.base,low];rfl
  obtain ⟨u,first,f,owns⟩ := membership_exec d st heap site.visible arg.cur arg.zero arg.cur
  have zero := (f.preserved 0 (by decide)).trans arg.zero
  have check : (Comparison.equal 2 0).target u=some (decide (y∈J.side d)) := by
    simp [Comparison.target,zero,owns]
  refine Tests.after (check_if check ?_ ?_) first f
  · intro hit
    have eq := Trim.unique_owner site.dis site.own_y hit
    refine (membership_exec (!d) st (f.heap.trans heap) (site.bound low)
      ((f.preserved 5 (by decide)).trans ptr) zero (f.right.trans arg.cur)).weaken ?_
    simp [Enabled,low,present,←eq]
  · intro miss
    have eq : d=g := by
      by_contra ne
      have opp : d=(!g) := by cases d <;> cases g <;> simp_all
      exact miss (opp ▸ site.own_y)
    subst d
    exact ⟨u,rfl,Fixed.refl _,by simp [owns,Enabled,miss]⟩

end Zig.Swing

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
