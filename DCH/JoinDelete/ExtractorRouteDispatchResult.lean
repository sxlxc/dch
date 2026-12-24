module

public import DCH.JoinDelete.ExtractorRouteDispatch
import Mathlib.Tactic

/-! Read back the stable bases and interpret the output on the live set when the final report does not trigger a recursive purge. -/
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


local notation "before_" => remainingSet previous_ live
local notation "reply_" => newlyVisible before_ (Finset.erase before_ (Cell.point pivot))
local notation "finishedSet_" => (leafPoints ys∪R∪U)

theorem Dispatch.result (act : dispatch_) (old : signalled_) (clean : CleanTop previous_ live)
    (fresh : pivot.point∈UpperChain previous_ → ∀q∈news_,live q=true) :
    z.heap=x'.heap ∧ z.reg 0=head B ∧ Chain z.heap 1 B ∧ B.map Cell.point=reply_ ∧
    (∀c∈B,c.base=D.base c.point) ∧
    Signalled D k x' y' F updated l r l₀ ys R U sd d (markBit live pivot.point) ∧
    CleanTop finishedSet_ (markBit live pivot.point) ∧
    remainingSet finishedSet_ (markBit live pivot.point)=(before_).erase pivot.point := by
  cases act with
  | hidden miss call run =>
    obtain ⟨alive,empty⟩ := clean.hidden miss
    refine ⟨rfl,(call.hidden miss).2,trivial,empty.symm,by simp,
      ⟨?_,old.homes,call.flags.change ?_⟩,alive,remaining_mark ..⟩
    · have mem : pivot∈(leaf_) := List.mem_append_right _ List.mem_cons_self
      have present : pivot.point∈oldSet_ := List.mem_toFinset.mpr (List.mem_map_of_mem mem)
      have hit := old.path.cover (Finset.mem_union_left _ (Finset.mem_union_left _ present))
      rw [call.heap]
      exact (old.path.index.mark_bits old.homes hit).active old.path
    intro q _
    exact ⟨And.right,fun h => ⟨fun eq => miss (eq ▸ h),h⟩⟩
  | visible exec =>
    have removed := exec.calls.removal
    have ok := fresh exec.calls.removed.descent.exposed
    exact ⟨rfl,exec.result.1,exec.result.2.1,exec.calls.result.2.2.1.trans (clean.report removed ok),
      exec.result.2.2,exec.ready,clean.erase removed ok,remaining_delete removed live⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
