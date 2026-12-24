module

public import DCH.JoinDelete.ExtractorRouteActive
import Mathlib.Tactic

/-! Peak including both post-call managers, and decoding from the heap after both publication walks. -/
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

def throughPeak (src : Entry) (x y x' y' : Site) (w t v : Local) (i j : ℕ)
    (ans out : CallResult Cache) :=
  max (deletePeak src x y x' w t i j ans out) (v.size+ops.space x'.data+ops.space y'.data)

private theorem final_space {m k p q a b r n z : ℕ}
    (low : a≤r*(1+n+0)) (upper : b≤r*(1+z+q))
    (size : k≤m+n+3*0) (last : p≤k+z+3*q) (cnt : q≤n+0) :
    p+a+b≤m+(combined r+1)*(1+n+z+0) := by
  have lo := low.trans (Nat.mul_le_mul_left _ (show 1+n+0≤1+n+z+0 by omega))
  have hi := upper.trans (Nat.mul_le_mul_left _ (show 1+z+q≤1+n+z+0 by omega))
  simp only [combined,Nat.add_mul,Nat.mul_assoc];omega

theorem Removed.fullPeak (run : removed_) (same : u.heap=src.heap) :
    throughPeak src x y x' y' w t v i j ans out≤src.size+(combined cap_+1)*room x y erase_ := by
  rw [throughPeak]
  apply max_le
  · exact (run.peak same).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have eq : u.size=src.size := congrArg Finset.card (congrArg Finmap.keys same)
  have dec := run.size
  obtain ⟨_,a,low⟩ := run.calls.lower.bounds
  obtain ⟨_,b,high⟩ := run.calls.upper.bounds
  have cnt := Paper.report_bound x.input sd pivot.point []
  refine le_trans ?_ (Nat.add_le_add_right (show w.size≤src.size by omega) _)
  exact final_space (n:=RimDelete.count x.input) (z:=RimDelete.count y.input)
    (q:=((erase_).output x.input).length) (k:=t.size) a b low high cnt

theorem Removed.decode (run : removed_) (done_ : restored_) :
    out.output.map (peek dst.heap)=(news_).map some := by
  rw [run.calls.report,List.map_map]
  apply List.map_congr_left
  intro q hq
  have seen : q∈y'.input.visible := by
    rw [run.calls.high,inputsAt_visible]
    exact (List.mem_filter.mp hq).1
  exact done_.ready.pair.right.physical.resident.1.valid q seen

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
