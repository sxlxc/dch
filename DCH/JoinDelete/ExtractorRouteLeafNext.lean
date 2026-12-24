module

public import DCH.JoinDelete.ExtractorRouteOldPins
import Mathlib.Tactic

/-! The shortened leaf remains threaded in both directions, with readable counters, owners and indices. -/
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

def Owners (h : Storage) (l : ℕ) (xs : List Cell) :=
  ∀c∈xs,FingerTree.Code.read h c.base 2=some (.ptr l)

theorem mem_before {q : Cell} (hq : q∈(without_)) (pivot : Cell) : q∈(pre++pivot::post) :=
  List.mem_append.mpr ((List.mem_append.mp hq).imp_right (List.mem_cons_of_mem _))

theorem Removed.leafNext (run : removed_) (frame : passed_) (post : restored_)
    (prior : Index D first_ other_ slots F) (cover : oldSet_⊆F)
    (before : Owners x.heap l₀ (leaf_)) :
    Promote.Leaf D dst.heap l₀ (without_) ∧ Owners dst.heap l₀ (without_) := by
  have cell (a) (ha : a∈l₀::(without_).map Cell.addr) :=
    run.retain.2.2 a ha
  have same (a) (ha : a∈l₀::(without_).map Cell.addr) := post.shared frame (a:=a)
    ⟨run.retain.2.1 (cell _ ha),run.retain.1.left.1 _ (cell _ ha),run.retain.1.right.1 _ (cell _ ha)⟩
  have base (c) (hc : c∈(without_)) : SharedAt first_ other_ c.base := by
    rw [run.leaf.bases _ hc]
    have mem : c.point∈oldSet_ := List.mem_toFinset.mpr (List.mem_map_of_mem (mem_before hc pivot))
    exact (prior _ (cover mem)).free _ List.mem_cons_self
  have th := run.leaf.thread
  have fw := th.forward.copy (k:=dst.heap)
    (fun a ha => (same a ha).2.2 _ (by decide) (by decide))
  have bw := th.backward.copy (k:=dst.heap)
    (fun a ha => (same a (by simpa only [List.mem_cons,List.mem_reverse] using ha)).2.2 _
      (by decide) (by decide))
  refine ⟨⟨⟨fw,bw,th.unique,build_chain _ fw.2 ?_⟩,
    ((same _ List.mem_cons_self).2.2 _ (by decide) (by decide)).trans run.leaf.count,
    run.leaf.points,run.leaf.bases,?_⟩,?_⟩
  · intro c hc
    have addr := (Chain.hasPayload th.cells hc).1
    have mem : c.point∈oldSet_ := List.mem_toFinset.mpr (List.mem_map_of_mem (mem_before hc pivot))
    refine ⟨((same _ (.tail _ (List.mem_map_of_mem hc))).2.2 _ (by decide) (by decide)).trans addr,?_⟩
    have row := (post.index _ (cover mem)).base
    unfold Base
    rw [run.leaf.bases c hc];exact row
  · intro c hc
    exact ((post.shared frame (base c hc)).2.2 _ (by decide) (by decide)).trans (run.leaf.index _ hc)
  · intro c hc
    have old := mem_before hc pivot
    have live : Base x.heap c := by rw [←run.descent.entry];exact
      (Chain.hasPayload run.descent.leaf.thread.cells old).2
    rw [(post.shared frame (base c hc)).2.2 _ (by decide) (by decide),FingerTree.Code.read,
      run.preserve.coords _ live]
    exact before _ old

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
