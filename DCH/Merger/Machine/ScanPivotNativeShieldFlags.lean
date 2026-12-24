module

public import DCH.Merger.Machine.ScanPivotNativeShieldActual
import Mathlib.Tactic

/-! Boolean tests over the two public neighbors. Their programs leave the request, its neighbors, the directory and heap untouched. -/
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

namespace Zig.Shield
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

structure Fixed (s t : Local) : Prop where
  heap : t.heap=s.heap
  arg : t.reg 0=s.reg 0
  pkt : t.reg 1=s.reg 1
  next : t.reg 4=s.reg 4
  prev : t.reg 5=s.reg 5
  zero : t.reg 6=s.reg 6
  root : t.reg 9=s.reg 9

theorem Fixed.trans (left_ : Fixed s t) {v : Local} (right_ : Fixed t v) : Fixed s v :=
  ⟨right_.heap.trans left_.heap,right_.arg.trans left_.arg,right_.pkt.trans left_.pkt,
    right_.next.trans left_.next,right_.prev.trans left_.prev,right_.zero.trans left_.zero,
    right_.root.trans left_.root⟩

def Checks (op : Small) (s : Local) (P : Prop) :=
  ∃t,op.exec s=some t ∧ Fixed s t ∧ (t.reg 8=.nil ↔ P)

variable {P₀ Q₀ : Prop} {a₀ b₀ : Small}

theorem Checks.then_do (run : a₀.exec s=some t) (frame : Fixed s t)
    (out : Checks b₀ t P₀) : Checks (.seq a₀ b₀) s P₀ := by
  obtain ⟨v,go,f,h⟩ := out
  exact ⟨v,by simp [Script.exec,run,go],frame.trans f,h⟩

theorem Checks.iff (run : Checks a₀ s P₀) (eq : P₀ ↔ Q₀) : Checks a₀ s Q₀ := by
  rw [←eq]
  exact run

theorem cond [Decidable P₀] {c : Comparison 10} (flag : c.target s=some (decide P₀))
    (yes : P₀ → Checks a₀ s Q₀) (no : ¬P₀ → Checks b₀ s Q₀) :
    Checks (.branch c a₀ b₀) s Q₀ := by
  by_cases pass : P₀
  · simpa only [Checks,Script.exec,flag,decide_eq_true pass,Option.bind_some,↓reduceIte] using yes pass
  · simpa only [Checks,Script.exec,flag,decide_eq_false pass,Option.bind_some,
      Bool.false_eq_true,↓reduceIte] using no pass

def yes : Small := assign (.clear 8)
def no : Small := assign (.copy 0 8)

theorem accept (h : P₀) : Checks yes s P₀ :=
  ⟨s.put 8 .nil,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,by simp [Store.put,h]⟩

theorem decline (entry : s.reg 0=.ptr i) (h : ¬P₀) : Checks no s P₀ :=
  ⟨s.put 8 (s.reg 0),rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,by simp [Store.put,entry,h]⟩

def either (a b : Small) : Small := .seq a (.branch (.equal 6 8) .skip b)

theorem combine (zero : s.reg 6=.nil) (first : Checks a₀ s P₀)
    (second : ∀t,Fixed s t → Checks b₀ t Q₀) : Checks (either a₀ b₀) s (P₀ ∨ Q₀) := by
  obtain ⟨t,ev,f,check⟩ := first
  have flag : (Comparison.equal 6 8).target t=some (decide P₀) := by
    simp [Comparison.target,f.zero,zero,←check,eq_comm]
  refine Checks.then_do ev f (cond flag ?_ ?_)
  · intro h
    exact ⟨t,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,by simp [check,h]⟩
  · intro h
    exact (second t f).iff (by simp [h])

theorem fixed_pair (s : Local) (u x : Point) : Fixed s (Tangent.pairOut s u x false) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fixed7 (s : Local) (w : Word) : Fixed s (s.put 7 w) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
