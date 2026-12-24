module

public import DCH.Merger.Machine.ScanPivotNativeBypassTest
import Mathlib.Tactic

/-! The cheap obstruction test leaves the original caller ABI intact, including on a missing right guard. -/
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

namespace Zig.Bypass
open March Memo Trim Region Glide Turn Phase
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def check (d : Bool) : Small := .seq (inspectRight d)
  (.seq (.branch (.equal 2 3) (assign (.clear 2)) (observe d)) (assign (.clear 3)))

theorem check_exec (init : Stored D dir l r A B I loc s.heap)
    (arg : s.reg 0=.ptr (loc p)) (root : s.reg 9=.ptr dir)
    (hp : p∈I.side d) (dis : exclusive I) (cut : I.visible=left++p::right) :
    ∃t,(check d).exec s=some t ∧ t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧
      t.reg 9=s.reg 9 ∧
      (Comparison.equal 2 3).target t=some (decide (¬Chord I d p left right)) := by
  obtain ⟨b,ev,eq,keep,pkt,dir_,next_,flag⟩ := inspectRight_exec d init arg cut
  by_cases same : Same I d right
  · rw [decide_eq_false (not_not.mpr same)] at flag
    obtain ⟨y,at_,side⟩ := same
    obtain ⟨reg,v⟩ := init.1.index
    have st : Staged ⟨reg,s.heap⟩ I dir l r A B loc I.visible :=
      ⟨v.legal,v.roots,v.directory,v.left,v.right,v.unique,v.reserved,v.uniqueHandle,v.separate,
        v.privateHeaders,v.refs,fun _ _ => id⟩
    have high : b.reg 4=.ptr (loc y) := by rw [next_,show right.head?=some y from at_];rfl
    have link : FingerTree.Code.read b.heap (loc p) 5=some (Publish.encode loc (BridgeCode.mixed I left.getLast? p)) := by
      rw [eq];exact incoming_iff.mp init.1.bridges _ _ _ cut
    obtain ⟨c,run,heap,base,packet,root_,test⟩ := observe_exec st eq hp dis cut at_ side (keep.trans arg)
      (dir_.trans root) high link
    refine ⟨c.put 3 .nil,?_,heap.trans eq,base.trans keep,packet.trans pkt,root_.trans dir_,?_⟩
    · simp only [check,Script.exec,ev,Option.bind_some,flag,Bool.false_eq_true,↓reduceIte,run];rfl
    · simp [Comparison.target,Store.put,test]
  · rw [decide_eq_true same] at flag
    have off : ¬Chord I d p left right := by
      rintro ⟨y,hy,side,_⟩
      exact same ⟨_,hy,side⟩
    refine ⟨(b.put 2 .nil).put 3 .nil,?_,eq,keep,pkt,dir_,?_⟩
    · simp only [check,Script.exec,ev,Option.bind_some,flag];rfl
    · rw [decide_eq_true off];rfl

theorem check_cost : (check d).cost≤218 := by cases d <;> decide +kernel

end Zig.Bypass

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
