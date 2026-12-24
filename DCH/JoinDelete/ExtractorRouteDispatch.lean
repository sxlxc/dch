module

public import DCH.JoinDelete.ExtractorRouteLiveTop
import Mathlib.Tactic

/-! Dispatch a deletion from its base without requiring the caller to determine visibility. -/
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
local notation "vis_" => (fun q => q∈UpperChain previous_)
local notation "signalled_" => Signalled D h x y F slots l r l₀ (leaf_) R U sd d live
local notation "marked_" => marked x.heap (D.base pivot.point)
local notation "low_" => (x.movedTo marked_)
local notation "high_" => (y.movedTo marked_)


variable {next z : Entry}
local notation "markedCall_" => Marked D x.heap F previous_ pivot.point live src next
local notation "finished_" => Exited D h low_ high_ F slots l r l₀ pre pivot post R U sd d
  next u i j w t v x' y' ans out A B dst

local notation "surf_" => Surfaced D h x y F slots l r l₀ pre pivot post R U sd d live
  src next u i j w t v x' y' ans out A B dst z

/-- The execution relation chooses its arm by reading the old flag.
The lower and upper calls use the linked stores in Surfaced. -/
inductive Dispatch (D : Physical.Directory) (h : Storage) (x y : Site) (F : Finset Point)
    (slots : Point → List ℕ) (l r l₀ : ℕ) (pre : List Cell) (pivot : Cell) (post : List Cell)
    (R U : Finset Point) (sd d : Bool) (live : Point → Bool) (src : Entry) :
    Storage → Site → Site → (Point → List ℕ) → List Cell → Entry → List Cell → ℕ → ℕ → Prop where
  | hidden {t : Entry} (low : pivot.point∉UpperChain (leafPoints (pre++pivot::post)∪R∪U))
      (start : Marked D x.heap F (leafPoints (pre++pivot::post)∪R∪U) pivot.point live src t)
      (run : markPath.Runs src t 12 src.size) :
      Dispatch D h x y F slots l r l₀ pre pivot post R U sd d live src
        h (x.movedTo t.heap) (y.movedTo t.heap) slots (pre++pivot::post) t [] 12
          (src.size+ops.space x.data+ops.space y.data)
  | visible {next : Entry} {u : Local} {i j : ℕ} {w t v : Local} {x' y' : Site}
      {ans out : CallResult Cache} {A B : List Cell} {dst z : Entry}
      (exec : Surfaced D h x y F slots l r l₀ pre pivot post R U sd d live
        src next u i j w t v x' y' ans out A B dst z) :
      Dispatch D h x y F slots l r l₀ pre pivot post R U sd d live src
        (restricted h w.heap) (x'.movedTo z.heap) (y'.movedTo z.heap) (added (added slots A) B)
        (pre++post) z B (surfacedTime ans out) (surfacedPeak src next dst x y x' y' w t v i j ans out)

variable {ys : List Cell} {updated : Point → List ℕ} {cost peak : ℕ}
local notation "dispatch_" => Dispatch D h x y F slots l r l₀ pre pivot post R U sd d live src
  k x' y' updated ys z B cost peak

theorem Signalled.dispatch (old : signalled_) (eq : src.heap=x.heap)
    (arg : src.reg 0=.ptr (D.base pivot.point)) :
    ∃k x' y' updated ys z B cost peak,
      Dispatch D h x y F slots l r l₀ pre pivot post R U sd d live src k x' y' updated ys z B cost peak := by
  obtain ⟨next,call,path⟩ := old.enter eq arg
  by_cases hit : pivot.point∈UpperChain previous_
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,run⟩ := old.surface call path hit
    exact ⟨_,_,_,_,_,_,_,_,_,.visible run⟩
  exact ⟨_,_,_,_,_,_,_,_,_,.hidden hit call (call.hidden hit).1⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
