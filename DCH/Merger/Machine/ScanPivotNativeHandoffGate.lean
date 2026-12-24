module

public import DCH.Merger.Machine.ScanPivotNativeHandoffClimb
import Mathlib.Tactic

/-! Test the two visible neighboring handles and their owner fields. An ordinary edit takes the existing program. A run endpoint carries both handles across its splice. -/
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

namespace Zig.Handoff
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def Trigger (I : Inputs) (d : Bool) (left right : List Point) :=
  ¬Same I d right ∧ right.head?≠none ∧ ∃u∈left.getLast?,u∈I.side d

theorem Trigger.points (h : Trigger I d left right) (cut : I.visible=left++p::right) :
    ∃u∈left.getLast?,∃y∈right.head?,Exit I d p u y := by
  obtain ⟨no,yes,u,last,own⟩ := h
  obtain ⟨y,high⟩ := Option.ne_none_iff_exists'.mp yes
  have opp : y∈I.side (!d) :=
    (Swing.side_or (advance_guard cut high).1).resolve_left (fun m => no ⟨_,high,m⟩)
  refine ⟨u,last,y,high,own,opp,?_⟩
  obtain ⟨P,rfl⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨Q,rfl⟩ := List.head?_eq_some_iff.mp high
  exact ⟨P,Q,by simpa using cut⟩

def gate (d : Bool) : Small := .seq (inspectRight d) (.seq (load 0 1 5)
  (.seq (assign (.clear 6)) (.branch (.equal 2 3)
    (.branch (.equal 6 4) (assign (.clear 3))
      (.branch (.equal 6 5) (assign (.clear 3)) (load 5 (SharedHandle.side d) 3)))
    (assign (.clear 3)))))

theorem gate_exec (d : Bool) (init : Stored D dir l r A B I loc s.heap)
    (arg : s.reg 0=.ptr (loc p)) (cut : I.visible=left++p::right) :
    ∃t,(gate d).exec s=some t ∧ t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧
      t.reg 9=s.reg 9 ∧ t.reg 4=Publish.encode loc right.head? ∧
      t.reg 5=Publish.encode loc left.getLast? ∧
      (Comparison.equal 3 6).target t=some (decide (¬Trigger I d left right)) := by
  obtain ⟨b,ev,eq,keep,pkt,dir_,next_,flag⟩ := inspectRight_exec d init arg cut
  have links := init.1.neighbors
  rw [cut,List.map_append,List.map_cons] at links
  have read : FingerTree.Code.read b.heap (loc p) 1=some (Publish.encode loc left.getLast?) := by
    rw [eq];simpa [name,Publish.encode,Option.map_map,Function.comp_def] using links.guards.1
  let c := b.put 5 (Publish.encode loc left.getLast?)
  let m := c.put 6 .nil
  have load_ : (load 0 1 5).exec b=some c := load_exec (keep.trans arg) read
  have clear : (assign (.clear 6) : Small).exec c=some m := rfl
  have cond : (Comparison.equal 2 3).target m=some (decide (¬Same I d right)) := flag
  have hit : (Comparison.equal 6 4).target m=some (decide (right.head?=none)) := by
    cases right <;> simp [Comparison.target,m,c,Store.put,next_,Publish.encode]
  have done_ (t : Local) (w : Word) (end_ : t=m.put 3 w)
      (ok : (gate d).exec s=some t) (result : w=.nil ↔ ¬Trigger I d left right) :
      (gate d).exec s=some t ∧ t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧
        t.reg 9=s.reg 9 ∧ t.reg 4=Publish.encode loc right.head? ∧
        t.reg 5=Publish.encode loc left.getLast? ∧
        (Comparison.equal 3 6).target t=some (decide (¬Trigger I d left right)) := by
    subst t
    exact ⟨ok,eq,keep,pkt,dir_,next_,rfl,by simp [Comparison.target,m,Store.put,result]⟩
  by_cases same : Same I d right
  · refine ⟨_,done_ _ .nil rfl ?_ (by simp [Trigger,same])⟩
    simp only [gate,Script.exec,ev,Option.bind_some,load_,clear,cond,decide_eq_false (not_not.mpr same),
      Bool.false_eq_true,↓reduceIte];rfl
  rw [decide_eq_true same] at cond
  by_cases none_ : right.head?=none
  · refine ⟨_,done_ _ .nil rfl ?_ (by simp [Trigger,none_])⟩
    simp only [gate,Script.exec,ev,Option.bind_some,load_,clear,cond,hit,decide_eq_true none_,↓reduceIte];rfl
  rw [decide_eq_false none_] at hit
  cases last : left.getLast? with
  | none =>
    rw [←last]
    have empty_ : (Comparison.equal 6 5).target m=some true := by
      simp [m,c,Store.put,Comparison.target,last,Publish.encode]
    refine ⟨_,done_ _ .nil rfl ?_ (by simp [Trigger,last])⟩
    simp only [gate,Script.exec,ev,Option.bind_some,load_,clear,cond,hit,empty_,Bool.false_eq_true,↓reduceIte]
    rfl
  | some u =>
    rw [←last]
    have pos : m.reg 5=.ptr (loc u) := by simp [m,c,Store.put,last,Publish.encode]
    have yes : (Comparison.equal 6 5).target m=some false := by
      simp [m,c,Store.put,Comparison.target,last,Publish.encode]
    have vis := mem_upperChain.mpr ((prev_iff cut).mp last).1
    obtain ⟨reg,es,ready,align_⟩ := init.1.expose
    obtain ⟨tag,link,mark⟩ := ready_members ready _ vis d
    rw [align_ _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp vis)))] at link
    have loadTag : (load 5 (SharedHandle.side d) 3).exec m=some (m.put 3 tag) :=
      load_exec pos (show FingerTree.Code.read b.heap (loc u) _=_ by rw [eq];exact link)
    refine ⟨_,done_ _ tag rfl ?_ (by simp [Trigger,same,none_,last,←mark])⟩
    simp only [gate,Script.exec,ev,Option.bind_some,load_,clear,cond,hit,yes,Bool.false_eq_true,
      ↓reduceIte,loadTag]

end Zig.Handoff

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
