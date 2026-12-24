module

public import DCH.JoinDelete.ExtractorRouteLeafNext
import Mathlib.Tactic

/-! The actual return heap is an admissible entry for the next visible leaf deletion. -/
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

theorem Clear.grow (before : Clear F slots l₀ xs)
    (mem : ∀i∈l₀::xs.map Cell.addr,i∈h.keys) (cells : PublishedAt h x y A) :
    Clear F (added slots A) l₀ xs := by
  intro q hq j hit
  unfold added at hit
  split at hit
  · rename_i found
    rcases List.mem_cons.mp hit with rfl|old
    · exact fun where_ => (cells _ (Classical.choose_spec found).1).2.2 (mem _ where_)
    exact before q hq _ old
  exact before q hq _ hit

structure Active (D : Physical.Directory) (h : Storage) (x y : Site) (F : Finset Point)
    (slots : Point → List ℕ) (l r l₀ : ℕ) (xs : List Cell) (R U : Finset Point)
    (sd d : Bool) : Prop where
  pair : OpenPair D h x y
  object : Promote.Leaf D x.heap l₀ xs
  inside : ∀i∈l₀::xs.map Cell.addr,i∈h.keys
  owners : Owners x.heap l₀ xs
  index : Index D x y slots F
  clear : Clear F slots l₀ xs
  path : OnPath h x y l r slots (leafPoints xs) R U
  lower : x.input=inputsAt sd (leafPoints xs) R
  upper : y.input=inputsAt d (leafPoints xs∪R) U
  first : Disjoint (leafPoints xs) R
  second : Disjoint (leafPoints xs∪R) U
  cover : leafPoints xs∪R∪U⊆F

local notation "active_" => Active D h x y F slots l r l₀ (leaf_) R U sd d

theorem Removed.again (run : removed_) (frame : passed_) (done_ : restored_)
    (before : active_) :
    Active D client_ (x'.movedTo dst.heap) (y'.movedTo dst.heap) F
      (added (added slots A) B) l r l₀ (without_) R U sd d := by
  have prior := run.reindex before.index before.clear
  have sub : oldSet_⊆F := fun _ hp =>
    before.cover (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
  have slots_ok : Clear F slots l₀ (without_) := by
    intro q hq j hit mem
    apply before.clear q hq j hit
    rcases List.mem_cons.mp mem with rfl|mem
    · exact List.mem_cons_self
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
    exact .tail _ (List.mem_map_of_mem (mem_before hc pivot))
  have low := slots_ok.grow run.retain.2.2 done_.before.lower.published
  have high := low.grow run.retain.2.2 done_.before.upper.published
  obtain ⟨leaf,owners⟩ := run.leafNext frame done_ prior sub before.owners
  have smaller := (run.descent.geometry (fun _ => true)).removal.subset
  have mid := Finset.union_subset_union smaller (Finset.Subset.refl R)
  exact ⟨done_.ready,leaf,run.retain.2.2,owners,done_.index,high,
    run.path frame done_ before.path prior sub,run.calls.low,run.calls.high,
    before.first.mono_left smaller,before.second.mono_left mid,
    (Finset.union_subset_union mid (Finset.Subset.refl U)).trans before.cover⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
