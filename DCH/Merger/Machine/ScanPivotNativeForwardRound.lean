module

public import DCH.Merger.Machine.ScanPivotNativeForwardCursor
import Mathlib.Tactic

/-! Each nonterminal probe either rejects one candidate in the edited slab or advances to one newly exposed opposing point. -/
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

def discard : Small := ops [.assignment (.copy 7 1),.assignment (.clear 2)]
def seek (d : Bool) : Small := .seq (challenge d) (.branch (.equal 2 0) (assign (.copy 7 4)) .skip)
def round (d : Bool) : Small :=
  .branch (.equal 1 0) (assign (.copy 4 2))
    (.seq (look d) (.branch (.equal 2 0) (seek d) discard))
def search (d : Bool) : Routine 10 9 := .repeatWhile (.equal 2 0) 0 ((round d).code 0)
theorem ticks (d : Bool) : (round d).cost≤300 := by cases d <;> decide +kernel

structure Cursor (s : Local) (loc : Point → ℕ) (b : Point) (C : List Point) : Prop where
  nil_ : s.reg 0=.nil
  active : s.reg 2=.nil
  left : s.reg 4=.ptr (loc b)
  cand : s.reg 1=Publish.encode loc C.head?

theorem Cursor.pair (at_ : Cursor s loc b (x::Q)) (st : Staged w J dir l r A B loc seen)
    (heap : s.heap=w.heap) (own : b∈J.side (!d)) (cut : J.side d=P++x::Q) : Pair s loc b x :=
  ⟨at_.nil_,at_.left,at_.cand,
    heap ▸ Tangent.fields st (Tangent.side_subset J _ (List.mem_toFinset.mpr own)),
    heap ▸ Tangent.fields st (Tangent.side_subset J d
      (List.mem_toFinset.mpr (cut ▸ List.mem_append_right _ List.mem_cons_self)))⟩

theorem Cursor.probe (at_ : Cursor s loc b (x::Q)) (st : Staged w J dir l r A B loc seen)
    (heap : s.heap=w.heap) (own : b∈J.side (!d)) (cut : J.side d=P++x::Q) :
    ∃t,Tangent.Frame s t ∧ Pair t loc b x ∧ t.reg 7=Publish.encode loc Q.head? ∧
      (round d).exec s=(if Passes b x Q.head? then seek d else discard).exec t := by
  have pair := at_.pair st heap own cut
  obtain ⟨t,run,f,right,cand,test⟩ := look_exec st heap pair cut
  have left : (Comparison.equal 1 0).target s=some false := by simp [Comparison.target,pair.right,pair.nil_]
  have cmp : (Comparison.equal 2 0).target t=some (decide (Passes b x Q.head?)) := by
    simp [Comparison.target,f.preserved 0 (by decide),pair.nil_,test]
  refine ⟨t,f,⟨(f.preserved 0 (by decide)).trans pair.nil_,(f.preserved 4 (by decide)).trans pair.left,
    right.trans pair.right,f.heap ▸ pair.a,f.heap ▸ pair.b⟩,cand,?_⟩
  simp only [round,Script.exec,left,Option.bind_some,Bool.false_eq_true,↓reduceIte,run,cmp,decide_eq_true_eq]
  split <;> rfl

theorem Cursor.reject (at_ : Cursor s loc b (x::Q)) (st : Staged w J dir l r A B loc seen)
    (heap : s.heap=w.heap) (own : b∈J.side (!d)) (cut : J.side d=P++x::Q)
    (bad : ¬Passes b x Q.head?) :
    ∃t,(round d).exec s=some t ∧ Held s t ∧ Cursor t loc b Q := by
  obtain ⟨m,f,pair,cand,eq⟩ := at_.probe st heap own cut
  let t := (m.put 1 (m.reg 7)).put 2 .nil
  rw [ite_eq_right bad] at eq
  exact ⟨t,eq, (held f).trans ⟨rfl,rfl,rfl,rfl⟩,pair.nil_,rfl,pair.left,cand⟩

theorem Cursor.seek (at_ : Cursor s loc b (x::Q)) (st : Staged w J dir l r A B loc seen)
    (heap : s.heap=w.heap) (own : J.side (!d)=U++b::V) (cut : J.side d=P++x::Q)
    (good : Passes b x Q.head?) :
    ∃t,Tangent.Frame s t ∧ Pair t loc b x ∧ t.reg 7=Publish.encode loc V.head? ∧
      (t.reg 2=.nil ↔ More b x V.head?) ∧
      (round d).exec s=(if More b x V.head? then assign (.copy 7 4) else (.skip : Small)).exec t := by
  obtain ⟨m,f,pair,_,eq⟩ := at_.probe st heap (own ▸ List.mem_append_right _ List.mem_cons_self) cut
  rw [ite_eq_left good] at eq
  obtain ⟨t,run,g,right,cand,test⟩ := challenge_exec st (f.heap.trans heap) pair own
  have cmp : (Comparison.equal 2 0).target t=some (decide (More b x V.head?)) := by
    simp [Comparison.target,g.preserved 0 (by decide),pair.nil_,test]
  refine ⟨t,f.trans g,⟨(g.preserved 0 (by decide)).trans pair.nil_,(g.preserved 4 (by decide)).trans pair.left,
    right.trans pair.right,g.heap ▸ pair.a,g.heap ▸ pair.b⟩,cand,test,?_⟩
  rw [eq]
  simp only [Forward.seek,Script.exec,Option.bind_some,run,cmp,decide_eq_true_eq]
  split <;> rfl

end Zig.Forward

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
