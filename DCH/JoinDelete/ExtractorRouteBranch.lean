module

public import DCH.JoinDelete.ExtractorRouteLit
import Mathlib.Tactic

/-! Branch on the stored flag. The hidden path finishes immediately and the other path starts the two-merger ascent. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Routed
open ForkPath.Borrowed.Compact
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open Books (ResidentState)
open History
open Zig

local notation "cap_" => bound Books.rate
variable {s : Cache} {g : Point → ℕ} {π : Equiv.Perm ℕ}
  {a : CallResult ResidentState}

open ExtractorMove (Local)
variable {D : Physical.Directory} {h : Storage} {dir l r i : ℕ}
  {u t : Local} {w z : History.State} {b : Port.Store}
  {book : LocatorTable} {e : Request} {fields : Port.Table a.state}

variable {k : Storage} {x : Cell} {xs A B : List Cell} {es : List Item}
open ExtractorInstall (cacheRows ready_copy)
open ForkPath.Borrowed

namespace Site
variable {x y : Site}

open Paper.Refresh

open Merger.Physical.BridgeCode (Script assign)
variable {j l₀ : ℕ} {pre post : List Cell} {pivot : Cell}
  {live : Point → Bool} {time units_ : ℕ}
local notation "leaf_" => pre++pivot::post
local notation "without_" => pre++post

variable {R U : Finset Point} {sd : Bool}
local notation "oldSet_" => (leafPoints (leaf_))
local notation "newSet_" => (leafPoints (without_))
local notation "erase_" => (eraseAt sd pivot.point)
local notation "down_" => Descent D h x y u l₀ pre pivot post R U sd d

variable {w v : Local} {ans out : CallResult Cache} {x' y' : Site}
local notation "first_" => (x.movedTo w.heap)
local notation "other_" => (y.movedTo w.heap)

local notation "removed_" => Removed D h x y u l₀ pre pivot post R U sd d i j w t v x' y' ans out

open LocatorStack (Stack BatchFrame After)
variable {slots : Point → List ℕ} {F : Finset Point}
local notation "client_" => (restricted h w.heap)
local notation "mid_" => newlyVisible (oldSet_∪R) (newSet_∪R)
local notation "news_" => newlyVisible (oldSet_∪R∪U) (newSet_∪R∪U)

variable {dst : Entry}
local notation "start_" => (v.extend (held j (t.reg 0)))
local notation "restored_" => Restored D client_ (x'.movedTo v.heap) y' slots
  mid_ news_ (t.reg 0) (v.reg 0) A B F l r start_ dst
local notation "passed_" => Passed first_ other_ (x'.movedTo v.heap) y' A B

variable {src : Entry}
local notation "active_" => Active D h x y F slots l r l₀ (leaf_) R U sd d
local notation "afterX_" => (x'.movedTo dst.heap)
local notation "afterY_" => (y'.movedTo dst.heap)
local notation "current_" => Active D client_ afterX_ afterY_ F (added (added slots A) B)
  l r l₀ (without_) R U sd d
local notation "exit_" => Exited D h x y F slots l r l₀ pre pivot post R U sd d
  src u i j w t v x' y' ans out A B dst


local notation "previous_" => (oldSet_∪R∪U)
local notation "later_" => (newSet_∪R∪U)

open RootDelete (marked)

def markPath : Routine 12 9 :=
  .seq 0 (markRoot.code 0) (.branch visibility (Routine.skip 12 9) locateAndErase)

local notation "vis_" => (fun q => q∈UpperChain previous_)
local notation "signalled_" => Signalled D h x y F slots l r l₀ (leaf_) R U sd d live
local notation "marked_" => marked x.heap (D.base pivot.point)
local notation "low_" => (x.movedTo marked_)
local notation "high_" => (y.movedTo marked_)

structure Marked (D : Physical.Directory) (H : Storage) (F : Finset Point)
    (S : Finset Point) (p : Point) (live : Point → Bool) (src next : Entry) : Prop where
  exec : (markRoot.code 0).Runs src next markRoot.cost src.size
  heap : next.heap=marked H (D.base p)
  result : next.reg 0=flag (D.base p) (decide (p∈UpperChain S))
  test : visibility.target next=some (decide (p∉UpperChain S))
  size : next.size=src.size
  flags : Signals D next.heap F (markBit live p) (fun q => q≠p ∧ q∈UpperChain S)

variable {next : Entry}
local notation "markedCall_" => Marked D x.heap F previous_ pivot.point live src next

theorem Signalled.enter (old : signalled_) (eq : src.heap=x.heap)
    (arg : src.reg 0=.ptr (D.base pivot.point)) :
    ∃next,Marked D x.heap F previous_ pivot.point live src next ∧
      Active D h low_ high_ F slots l r l₀ (leaf_) R U sd d := by
  have mem : pivot∈(leaf_) := List.mem_append_right _ List.mem_cons_self
  have present : pivot.point∈oldSet_ := List.mem_toFinset.mpr (List.mem_map_of_mem mem)
  have hit := old.path.cover (Finset.mem_union_left _ (Finset.mem_union_left _ present))
  obtain ⟨next,run,heap,val,test,size⟩ := markRoot_runs old.flags hit eq arg
  have update := old.path.index.mark_bits old.homes hit
  refine ⟨next,⟨run,heap,?_,?_,size,by rw [heap];exact old.flags.mark old.path.index hit⟩,
    update.active old.path⟩
  · by_cases v : pivot.point∈UpperChain previous_ <;> simpa [v] using val
  · by_cases v : pivot.point∈UpperChain previous_ <;> simpa [v] using test

theorem Marked.hidden (call : markedCall_) (miss : pivot.point∉UpperChain previous_) :
    markPath.Runs src next (markRoot.cost+2) src.size ∧ next.reg 0=.nil := by
  have test := call.test
  rw [decide_eq_true miss] at test
  have run := Routine.branch_runs (P:=Routine.skip 12 9) (Q:=locateAndErase) test (Routine.skip_runs next)
  refine ⟨(Routine.seq_runs 0 call.exec run).mono (by omega) (by simp [call.size]),?_⟩
  rw [call.result,decide_eq_false miss];rfl

theorem Marked.launch (call : markedCall_) (hit : pivot.point∈UpperChain previous_)
    (run : locateAndErase.Runs next (prepared w i j) 50 next.size) :
    markPath.Runs src (prepared w i j) (markRoot.cost+52) src.size := by
  have test := call.test
  simp only [hit,not_true_eq_false,decide_false] at test
  have branch := Routine.branch_runs (P:=Routine.skip 12 9) (Q:=locateAndErase) test run
  exact (Routine.seq_runs 0 call.exec branch).mono (by omega) (by simp [call.size])

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
