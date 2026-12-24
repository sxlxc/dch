module

public import DCH.JoinDelete.ExtractorRouteOpening
import Mathlib.Tactic

/-! Reserve space for later reports without accumulating the peak of every operation. -/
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


theorem Step.growth (call : Step D x e u t i x' ans) :
    t.size+2=u.size+2*e.packet.length+ans.output.length ∧
    RimDelete.count x'.input+1=RimDelete.count x.input+e.packet.length := by
  obtain ⟨a,fields,z,act,rfl⟩ := call
  have delta := RimDelete.count_delta
    (Merger.Physical.PaperReplace.Direct.Symbolic.Rep.legal act.executed.prior.ready)
    act.executed.eligible.edit
  rw [act.ordered,List.length_map]
  refine ⟨act.executed.changed.size,?_⟩
  change RimDelete.count z.input+1=_
  rw [act.executed.update]
  exact delta

/-- Each hidden lower input can need a new occurrence and a copy in
the parent merger. The unused credit pays for a future upper report. -/
def spare (x y : Site) := 4*x.hidden+y.hidden
def occupancy (x y : Site) := 1+RimDelete.count x.input+RimDelete.count y.input+x.hidden

theorem Removed.budget (act : removed_) :
    v.size+spare x' y'≤w.size+spare x y ∧ occupancy x' y'≤occupancy x y := by
  have report : ((erase_).output x.input).length=ans.output.length := by
    rw [act.calls.lower.public.2.1,List.length_map]
    rfl
  have a : t.size+2=w.size+2*0+ans.output.length := act.calls.lower.growth.1
  have b : v.size+2=t.size+2*((erase_).output x.input).length+out.output.length :=
    act.calls.upper.growth.1
  have hx : x'.hidden+ans.output.length≤x.hidden+0 := act.calls.lower.hidden
  have hy : y'.hidden+out.output.length≤y.hidden+((erase_).output x.input).length := act.calls.upper.hidden
  have cx : RimDelete.count x'.input+1=RimDelete.count x.input+0 := act.calls.lower.growth.2
  have cy : RimDelete.count y'.input+1=RimDelete.count y.input+((erase_).output x.input).length :=
    act.calls.upper.growth.2
  unfold spare occupancy
  omega

theorem Surfaced.budget (act : surf_) :
    z.size+spare x' y'≤src.size+spare x y ∧ occupancy x' y'≤occupancy x y := by
  refine ⟨?_,act.calls.removed.budget.2⟩
  have growth : v.size+spare x' y'≤w.size+spare x y := act.calls.removed.budget.1
  have a : w.size≤src.size := act.front.output_size
  have b : dst.size≤v.size := act.calls.posted.run.output_size
  have c := act.publish.output_size
  omega

def allowance (x y : Site) := spare x y+(combined cap_+1)*occupancy x y

theorem Dispatch.budget (act : dispatch_) (old : signalled_) :
    z.size+allowance x' y'≤src.size+allowance x y ∧ peak≤src.size+allowance x y := by
  refine ⟨?_,(act.space old).trans ?_⟩
  · cases act with
    | hidden _ call => exact le_of_eq (congrArg (· + allowance x y) call.size)
    | visible exec =>
      have amount := exec.budget
      unfold allowance
      rw [←Nat.add_assoc,←Nat.add_assoc]
      exact Nat.add_le_add amount.1 (Nat.mul_le_mul_left _ amount.2)
  unfold allowance
  apply Nat.add_le_add_left
  exact (Nat.mul_le_mul_left _ (show room x y erase_≤occupancy x y by
    change 1+RimDelete.count x.input+RimDelete.count y.input+0≤_
    unfold occupancy
    omega)).trans (Nat.le_add_left ..)

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
