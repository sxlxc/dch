module

public import DCH.JoinDelete.ExtractorRouteCascadeReport
import Mathlib.Tactic

/-! Delete by a base locator through all exposed marks belonging to this leaf. -/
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


theorem hidden_store (run : dispatch_) (miss : pivot.point∉UpperChain previous_) :
    leafPoints ys∪R∪U=previous_ := by
  cases run with
  | hidden => rfl
  | visible act => exact False.elim (miss act.calls.removed.descent.exposed)

variable {g : Route} {cur last mid : Cursor} {cells : List Cell}
local notation "unit_" => (rate (Port.revised Books.rate)+133)

variable {pending acc result : List Point} {visits deaths generated : ℕ}
local notation "cascade_" => CleanRun (g.purgeStep live) live cur pending acc last result visits deaths generated

local notation "before_" => remainingSet (g.store cur) live

theorem Route.call.hidden (run : g.call live cur p last cells) (old : g.Valid live cur)
    (clean : CleanTop (g.store cur) live) (miss : p∉UpperChain (g.store cur)) :
    g.Valid (markBit live p) last ∧ cells=[] ∧ g.store last=g.store cur := by
  obtain ⟨a,pivot,b,fee,peak,eq,rfl,act,_,_⟩ := run
  have path := old.1
  rw [eq] at path
  unfold Route.store at clean miss ⊢
  rw [eq] at clean miss ⊢
  obtain ⟨heap,_,_,data,_,ok,_,_⟩ := act.result path clean (fun seen => False.elim (miss seen))
  rw [(clean.hidden miss).2] at data
  refine ⟨⟨ok,heap⟩,List.map_eq_nil_iff.mp data,?_⟩
  exact hidden_store act miss

theorem Route.localMarks.after (same : g.localMarks live) (ready : g.Valid live cur)
    (here : p∈leafPoints cur.cells) : g.localMarks (markBit live p) := by
  have a := Finset.disjoint_left.mp ready.1.path.first here
  have b := Finset.disjoint_left.mp ready.1.path.second (Finset.mem_union_left _ here)
  intro q hq
  have ne : q≠p := fun e => (Finset.mem_union.mp hq).elim (fun h => a (e ▸ h)) (fun h => b (e ▸ h))
  rw [markBit,ite_eq_right ne,same _ hq]

theorem Route.finish (ready : g.Valid live cur) (clean : CleanTop (g.store cur) live)
    (same : g.localMarks live) (here : p∈leafPoints cur.cells) :
    ∃mid cells last visits deaths generated,
      g.call live cur p mid cells ∧
      CleanRun (g.purgeStep (markBit live p)) (markBit live p) mid (cells.map Cell.point) []
        last (newlyVisible (before_) ((before_).erase p)).reverse visits deaths generated ∧
      g.Valid (markBit live p) last ∧
      CleanTop (g.store last) (markBit live p) ∧
      remainingSet (g.store last) (markBit live p)=(before_).erase p := by
  obtain ⟨mid,cells,call⟩ := Route.start ready here
  by_cases seen : p∈UpperChain (g.store cur)
  · have safe := same.after ready here
    obtain ⟨next,act,_,_,report,_⟩ := call.exposed seen
    obtain ⟨a,b,hull⟩ := List.append_of_mem seen
    have order := act.splice hull
    rw [←report] at order
    obtain ⟨last,output,visits,deaths,generated,valid,run,chain,lit,sub,keep⟩ :=
      clean_total g.store (markBit live p) (g.purgeStep (markBit live p)) (g.Valid (markBit live p))
        (fun _ h _ hp dead => Route.expose safe h hp dead) mid next _ [] _ _ order
    obtain ⟨alive,change,data⟩ := surviving_report clean hull act chain lit sub keep
    rw [List.append_nil,data] at run
    exact ⟨mid,cells,last,visits,deaths,generated,call,run,valid,alive,change⟩
  obtain ⟨next,rfl,state⟩ := call.hidden ready clean seen
  obtain ⟨alive,empty⟩ := clean.hidden seen
  refine ⟨mid,[],mid,0,0,0,call,?_,next,state ▸ alive,?_⟩
  · rw [empty]
    exact .nil
  rw [state,remaining_mark]

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
