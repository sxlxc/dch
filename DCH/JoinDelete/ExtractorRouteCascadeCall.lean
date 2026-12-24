module

public import DCH.JoinDelete.ExtractorRouteCascadeState
import Mathlib.Tactic

/-! Removing an exposed mark returns the raw ordered report even if further marks occur. -/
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
variable {ys : List Cell} {updated : Point → List ℕ} {cost peak : ℕ}
local notation "dispatch_" => Dispatch D h x y F slots l r l₀ pre pivot post R U sd d live src
  k x' y' updated ys z B cost peak


local notation "laterSet_" => (leafPoints ys∪R∪U)

theorem Dispatch.exposed (run : dispatch_) (seen : pivot.point∈UpperChain previous_) :
    z.heap=x'.heap ∧ z.reg 0=head B ∧ Chain z.heap 1 B ∧
    B.map Cell.point=newlyVisible previous_ laterSet_ ∧ (∀c∈B,c.base=D.base c.point) ∧
    Signalled D k x' y' F updated l r l₀ ys R U sd d (markBit live pivot.point) ∧
    Removal (fun _ => true) previous_ laterSet_ pivot.point := by
  cases run with
  | hidden low => exact False.elim (low seen)
  | visible exec =>
    exact ⟨rfl,exec.result.1,exec.result.2.1,exec.calls.result.2.2.1,exec.result.2.2,
      exec.ready,exec.calls.removal⟩

variable {g : Route} {cur last mid : Cursor} {cells : List Cell}
local notation "unit_" => (rate (Port.revised Books.rate)+133)

theorem Route.call.exposed (run : g.call live cur p last cells)
    (seen : p∈UpperChain (g.store cur)) :
    g.Valid (markBit live p) last ∧ Removal (fun _ => true) (g.store cur) (g.store last) p ∧
    last.mem.reg 0=head cells ∧ Chain last.mem.heap 1 cells ∧
    cells.map Cell.point=newlyVisible (g.store cur) (g.store last) ∧
    (∀c∈cells,c.base=g.dir.base c.point) := by
  obtain ⟨a,pivot,b,fee,peak,eq,rfl,act,_,_⟩ := run
  unfold Route.store at *
  rw [eq] at seen ⊢
  obtain ⟨heap,hd,chain,data,bases,ready,removal⟩ := act.exposed seen
  exact ⟨⟨ready,heap⟩,removal,hd,chain,data,bases⟩

theorem Route.call.budget (run : g.call live cur p last cells) (ok : g.Valid live cur) :
    last.work+last.reserve≤cur.work+cur.reserve+unit_*(1+cells.length) ∧
    last.capacity≤cur.capacity ∧ last.peak≤max cur.peak cur.capacity ∧ cur.work≤last.work := by
  obtain ⟨a,pivot,b,fee,peak,eq,rfl,act,time,space⟩ := run
  have ready := ok.1
  rw [eq] at ready
  have bound := act.budget ready
  refine ⟨?_,bound.1,?_,time ▸ Nat.le_add_right ..⟩
  · rw [time,Nat.add_assoc,Nat.add_assoc]
    exact Nat.add_le_add_left act.paid _
  rw [space]
  exact max_le_max (le_refl _) bound.2

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
