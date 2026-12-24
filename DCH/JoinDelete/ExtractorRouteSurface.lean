module

public import DCH.JoinDelete.ExtractorRouteBranch
import Mathlib.Tactic

/-! The visible branch from the stable base through the final visibility walk and return. -/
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

def surfacedTime (ans out : CallResult Cache) :=
  throughReturn ans out+12+1+(5*out.output.length+9)

def deletionRate := rate (Port.revised Books.rate)+133

/-- The first executable prefix includes both the mark and the splice.
The two replacements, the stack publication and the final flag scan are
all indexed by the same intermediate stores and reports. -/
structure Surfaced (D : Physical.Directory) (h : Storage) (x y : Site) (F : Finset Point)
    (slots : Point → List ℕ) (l r l₀ : ℕ) (pre : List Cell) (pivot : Cell) (post : List Cell)
    (R U : Finset Point) (sd d : Bool) (live : Point → Bool)
    (src next : Entry) (u : Local) (i j : ℕ) (w t v : Local) (x' y' : Site)
    (ans out : CallResult Cache) (A B : List Cell) (dst z : Entry) : Prop where
  prior : Signalled D h x y F slots l r l₀ (pre++pivot::post) R U sd d live
  mark : Marked D x.heap F (leafPoints (pre++pivot::post)∪R∪U) pivot.point live src next
  front : markPath.Runs src (prepared w i j) 62 src.size
  calls : Exited D h (x.movedTo next.heap) (y.movedTo next.heap) F slots
    l r l₀ pre pivot post R U sd d next u i j w t v x' y' ans out A B dst
  publish : advertise.Runs dst z (5*out.output.length+9) dst.size
  result : z.reg 0=head B ∧ Chain z.heap 1 B ∧ ∀c∈B,c.base=D.base c.point
  ready : Signalled D (restricted h w.heap) (x'.movedTo z.heap) (y'.movedTo z.heap) F
    (added (added slots A) B) l r l₀ (pre++post) R U sd d (markBit live pivot.point)
  decoded : out.output.map (peek z.heap)=
    (newlyVisible (leafPoints (pre++pivot::post)∪R∪U) (leafPoints (pre++post)∪R∪U)).map some

theorem Signalled.surface (old : signalled_) (start : markedCall_)
    (path : Active D h low_ high_ F slots l r l₀ (leaf_) R U sd d)
    (hit : pivot.point∈UpperChain previous_) :
    ∃u i j w t v x' y' ans out A B dst z,
      Surfaced D h x y F slots l r l₀ pre pivot post R U sd d live
        src next u i j w t v x' y' ans out A B dst z := by
  have arg := start.result
  rw [decide_eq_true hit] at arg
  obtain ⟨u,i,j,w,t,v,x',y',ans,out,A,B,dst,act,pin⟩ := path.pinned_run start.heap arg hit
  have bits := start.flags
  rw [start.heap] at bits
  obtain ⟨z,go,first,chain,bases,_,final,decode⟩ := act.advertise pin old.homes bits
  have len := congrArg List.length act.removed.calls.report
  rw [List.length_map] at len
  rw [←len] at go
  have actual := start.launch hit act.prefix_run
  refine ⟨u,i,j,w,t,v,x',y',ans,out,A,B,dst,z,old,start,actual,?_,go,
    ⟨first,chain,bases⟩,final,decode⟩
  rw [start.heap];exact act

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
