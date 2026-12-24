module

public import DCH.JoinDelete.ExtractorRouteFullPeak
import Mathlib.Tactic

/-! A deletion at either child orientation enters from just the requested point base. -/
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

theorem Active.find (ok : active_) (entry : src.heap=x.heap) (arg : src.reg 0=.ptr (D.base pivot.point))
    (hit : pivot.point∈UpperChain (oldSet_∪R∪U)) :
    ∃u i j, Descent D h x y u l₀ pre pivot post R U sd d ∧
      Pinned h x y slots l r pivot.point i j ∧ Selected h x y pivot.point i j ∧
      (fetchSlots.code 0).Runs src (u.extend (saved i j)) 6 src.size ∧ u.heap=src.heap := by
  have mem : pivot∈(leaf_) := List.mem_append_right _ List.mem_cons_self
  have present : pivot.point∈oldSet_ := List.mem_toFinset.mpr (List.mem_map_of_mem mem)
  obtain ⟨i,j,pin⟩ := ok.path.find present hit
  have ix := ok.index pivot.point (ok.cover (Finset.mem_union_left _ (Finset.mem_union_left _ present)))
  obtain ⟨high,low⟩ := pin.down ix
  have owner := ok.owners _ mem
  rw [ok.object.bases _ mem] at owner
  rw [←entry] at high low owner
  obtain ⟨u,addr,heap,base,root⟩ := fetchSlots_runs arg owner high low
  have same := heap.trans entry
  exact ⟨u,i,j,⟨ok.pair,same,by rw [same];exact ok.object,ok.inside,
    by rw [ok.object.bases _ mem];exact base,root,ok.lower,ok.upper,ok.first,ok.second,hit⟩,
    pin,pin.selected ix,addr,heap⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
