module

public import DCH.JoinDelete.ExtractorRouteSurface
import Mathlib.Tactic

/-! Account for both base inspections and the last packet walk. The work bound uses only the final report. -/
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

def surfacedPeak (src next dst : Entry) (x y x' y' : Site) (w t v : Local) (i j : ℕ)
    (ans out : CallResult Cache) :=
  max src.size (max (throughPeak next x y x' y' w t v i j ans out) dst.size)

private theorem finish_paid {a b w r k : ℕ} (bill : w+b≤a+(r+111)*(1+k)) :
    w+12+1+(5*k+9)+b≤a+(r+133)*(1+k) := by
  rw [Nat.add_mul] at bill ⊢
  omega

private theorem close_bill (ans out : CallResult Cache) (b a k r : ℕ)
    (bill : throughReturn ans out+b≤a+(r+111)*(1+out.output.length)) (len : out.output.length=k) :
    surfacedTime ans out+b≤a+(r+133)*(1+k) := by
  subst k
  exact finish_paid bill

theorem Surfaced.paid (act : surf_) :
    surfacedTime ans out+equity (x'.movedTo z.heap) (y'.movedTo z.heap) ≤
      equity x y+(rate (Port.revised Books.rate)+133)*(1+(news_).length) := by
  have amount := congrArg List.length act.calls.removed.calls.report
  rw [List.length_map] at amount
  exact close_bill ans out _ _ _ (rate (Port.revised Books.rate)) (act.calls.removed.fullCharge z.heap) amount

theorem Surfaced.peak (act : surf_) :
    surfacedPeak src next dst x y x' y' w t v i j ans out ≤
      src.size+(combined cap_+1)*room x y erase_ := by
  have bill : throughPeak next x y x' y' w t v i j ans out≤
      next.size+(combined cap_+1)*room x y erase_ := act.calls.peak
  have copy : dst.size≤v.size := act.calls.posted.run.output_size
  have prior : dst.size≤throughPeak next x y x' y' w t v i j ans out :=
    copy.trans (le_max_of_le_right ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  rw [act.mark.size] at bill
  exact max_le (Nat.le_add_right ..) (max_le bill (prior.trans bill))

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
