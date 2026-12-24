module

public import DCH.JoinDelete.ExtractorRouteWire
import Mathlib.Tactic

/-! Read two certified public slots by following base pointers in the joined heap. -/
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

variable {m n n' k' : Mem} {thirdRoot N V l' r' : ℕ}
  {init₀ init₁ : CallResult Cache} {slots : Point → List ℕ}
local notation "init_" => Initialized D m l₀ r thirdRoot oldSet_ R U N V n n' x y init₀ init₁
local notation "wired_" => Wired D m l₀ r thirdRoot oldSet_ R U N V slots n n' k' x y init₀ init₁
local notation "lowSite_" => (x.movedTo k'.heap)
local notation "topSite_" => (y.movedTo k'.heap)

variable {src : Entry}
local notation "call_" =>
  Removed D m.heap lowSite_ topSite_ u l₀ pre pivot post R U false false i j w t v x' y' ans out
local notation "news_" => newlyVisible (oldSet_∪R∪U) (newSet_∪R∪U)

theorem Wired.lookup (joined : wired_) (leaf : Promote.Leaf D m.heap l₀ (leaf_))
    (owner : FingerTree.Code.read m.heap pivot.base 2=some (.ptr l₀))
    (entry : src.heap=k'.heap) (base : src.reg 0=.ptr pivot.base)
    (hit : pivot.point∈UpperChain (oldSet_∪R∪U)) :
    ∃u i j, Descent D m.heap lowSite_ topSite_ u l₀ pre pivot post R U false false ∧
      Selected m.heap lowSite_ topSite_ pivot.point i j ∧
      (fetchSlots.code 0).Runs src (u.extend (saved i j)) 6 src.size ∧ u.heap=src.heap := by
  obtain ⟨_,_,_,_,act,_⟩ := joined.links
  have mem : pivot∈(leaf_) := List.mem_append_right _ List.mem_cons_self
  have atLow : pivot.point∈oldSet_∪R := Finset.mem_union_left _
    (List.mem_toFinset.mpr (List.mem_map_of_mem mem))
  obtain ⟨i,j,selected,up,down⟩ := act.links atLow hit
  have read_ : FingerTree.Code.read k'.heap pivot.base 2=some (.ptr l₀) :=
    (act.owner (SharedHandle.Retained.read_live owner)).trans
      (SourceSplice.Extends.read act.setup.old owner)
  rw [←leaf.bases _ mem] at up
  rw [←entry] at read_ up down
  obtain ⟨u,run,heap,point,head_⟩ := fetchSlots_runs base read_ up down
  obtain ⟨_,_,_,_,child,_,parent_⟩ := joined.init.run
  have cur := heap.trans entry
  refine ⟨u,i,j,⟨act.open_,cur,?_,?_,point,head_,child.input,parent_.input,
    joined.init.shape.1,joined.init.shape.2,hit⟩,selected,run,heap⟩
  · rw [cur];exact act.leaf leaf
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact SharedHandle.Retained.read_live leaf.count
    · exact leaf.thread.cells.live _ hq

def deletePeak (src : Entry) (x y x' : Site) (w t : Local) (i j : ℕ)
    (ans out : CallResult Cache) :=
  max (src.size+ops.space x.data+ops.space y.data) (space x' y (args w i j) t ans out)

theorem Removed.peak (run : removed_) (same : u.heap=src.heap) :
    deletePeak src x y x' w t i j ans out≤src.size+combined cap_*room x y erase_ := by
  have eq : u.size=src.size := congrArg Finset.card (congrArg Finmap.keys same)
  have dec := run.size
  rw [deletePeak]
  apply max_le
  · have first : ops.space x.data≤cap_*(1+RimDelete.count x.input) := by
      rw [RimDelete.count,←Nat.add_assoc];exact run.descent.open_.pair.left.live
    have second : ops.space y.data≤cap_*(1+RimDelete.count y.input) := by
      rw [RimDelete.count,←Nat.add_assoc];exact run.descent.open_.pair.right.live
    have low := first.trans (Nat.mul_le_mul_left _ (show 1+RimDelete.count x.input≤
      room x y erase_ by unfold room;omega))
    have high := second.trans (Nat.mul_le_mul_left _ (show 1+RimDelete.count y.input≤
      room x y erase_ by unfold room;omega))
    rw [combined,Nat.add_mul,Nat.mul_assoc]
    omega
  · have pay : space x' y (args w i j) t ans out≤w.size+combined cap_*room x y erase_ :=
      run.calls.peak
    exact pay.trans (Nat.add_le_add_right (by omega) _)

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
