module

public import DCH.Merger.Machine.ScanPivotNativeGlideLink
import Mathlib.Tactic

/-! One strict-turn test on the next opposing handle decides whether to advance. -/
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

def inspect : Small := .branch (.equal 7 0) no (orientation true)
def tick (g : Bool) : Small := .seq (follow 4 g)
  (.seq inspect (.branch (.equal 2 0) (assign (.copy 7 4)) .skip))
def seekAhead (g : Bool) : Routine 10 9 := .repeatWhile (.equal 2 0) 0 ((tick g).code 0)

theorem inspect_exec (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (vis : y∈J.visible) (cut : J.side g=P++x::Q)
    (zero : s.reg 0=.nil) (cur : s.reg 1=.ptr (loc y))
    (cand : s.reg 4=.ptr (loc x)) (next_ : s.reg 7=Publish.encode loc Q.head?) :
    Tests inspect s (∃z∈Q.head?,Scan.strictTurn x z y) := by
  cases Q with
  | nil =>
    have test : (Comparison.equal 7 0).target s=some true := by simp [Comparison.target,next_,zero,Publish.encode]
    obtain ⟨_,go,f,flag⟩ := reject cur
    exact ⟨_,by simp [inspect,Script.exec,test,go],f,by simpa using flag⟩
  | cons z Q =>
    have test : (Comparison.equal 7 0).target s=some false := by simp [Comparison.target,next_,zero,Publish.encode]
    have hx : x∈J.side g := by simp [cut]
    have hz : z∈J.side g := by simp [cut]
    have field (b : Point) (h : b∈J.side g) : Tangent.At s.heap (loc b) b :=
      heap ▸ Tangent.fields st (Tangent.side_subset _ _ (List.mem_toFinset.mpr h))
    have arg : March.Args s loc x z y :=
      ⟨field _ hx,field _ hz,heap ▸ Tangent.fields st (upperVertices_subset _ (mem_upperChain.mp vis)),
        cand,next_,cur⟩
    obtain ⟨_,go,f,flag⟩ := March.turn_exec arg true
    exact ⟨_,by simp [inspect,Script.exec,test,go],f,by simpa using flag⟩

theorem probe_step (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (vis : y∈J.visible) (cut : J.side g=P++x::Q) (zero : s.reg 0=.nil)
    (cur : s.reg 1=.ptr (loc y)) (cand : s.reg 4=.ptr (loc x)) :
    ∃b,(tick g).exec s=some b ∧ b.heap=s.heap ∧ Stayed s b ∧ b.reg 1=s.reg 1 ∧
      (b.reg 2=.nil ↔ ∃z∈Q.head?,Scan.strictTurn x z y) ∧
      b.reg 4=(if b.reg 2=.nil then Publish.encode loc Q.head? else .ptr (loc x)) := by
  let a := s.put 7 (Publish.encode loc Q.head?)
  have run : (follow 4 g).exec s=some a := follow_next st heap cut cand zero
  obtain ⟨b,go,f,flag⟩ := inspect_exec (s:=a) st heap vis cut zero cur cand rfl
  have stay : Stayed s b := (show Stayed s a from ⟨rfl,rfl,rfl⟩).trans (stayed f.toFrame)
  have nil_ := stay.nil_.trans zero
  by_cases on : b.reg 2=.nil
  · have test : (Comparison.equal 2 0).target b=some true := by simp [Comparison.target,on,nil_]
    refine ⟨b.put 4 (b.reg 7),?_,f.heap,⟨stay.nil_,stay.base,stay.far_⟩,f.right,flag,?_⟩
    · simp only [tick,Script.exec,run,Option.bind_some,go,test,↓reduceIte];rfl
    · change b.reg 7=(if b.reg 2=.nil then _ else _)
      rw [ite_eq_left on];exact f.cand
  · have test : (Comparison.equal 2 0).target b=some false := by simp [Comparison.target,on,nil_]
    refine ⟨b,?_,f.heap,stay,f.right,flag,?_⟩
    · simp [tick,Script.exec,run,go,test]
    · rw [ite_eq_right on];exact (f.preserved 4 (by decide)).trans cand

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
