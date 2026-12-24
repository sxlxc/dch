module

public import DCH.Hull.ChartSlotGroveIndexSubset
public import DCH.Hull.ChartSlotGroveKeep
import Mathlib.Tactic

/-! Assemble a complete updated family in the returned heap restriction, with unchanged weight and erased site set. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

open Parametric
open Outer (Block)
open JoinDelete.Physical.JoinFork (extends_mem)

variable {n : ℕ} {out fresh : Block rep}
  (call : Turn (K:=K) (node:=node) (x:=x) (S:=S) (n:=n) v w s c skipped)
  (all_ : K.keys ⊆ s.heap.keys)
  (paths : LocalPaths d K H c.heap v.root)

local notation "lhs" => (v.leftBlock.lines.erase p)
local notation "rhs" => (v.rightBlock.lines.erase p)
local notation "incoming" => (slice K v.prior s.heap)
local notation "outgoing" => (slice K H c.heap)

include call all_ paths in
theorem Turn.filtered (childHull : JoinVisibility.HullList d s.heap (v.chosen.lines.erase p) Z)
    (rows : Thread s.heap v.nodeOf Z) :
    ∃q : Wire.Mounted incoming outgoing d lhs rhs (Left v Z) (Right v Z)
      v.leftNode v.rightNode v.child v.leaf v.root, Indexed q ∧
      At d outgoing (lhs∪rhs) v.root q.fork.upper := by
  have outside := call.route.stack.enclosed
  obtain ⟨q,index,origin⟩ := call.remount_detail childHull rows (slice_more K v.prior s.heap)
    (slice_away call.sleeping outside)
  have contents (i) (hi : i∈q.fork.ownedRows) (live : i∈K.keys) : i∈H.keys :=
    v.pair.owned_live _ (origin i hi (all_ live))
  let now := within q v.pair.extends_ contents
  refine ⟨now,inside_index q v.pair.extends_ contents index,now.parent.level,
    now.currentImage.upperHull,Option.map_eq_some_iff.mpr ⟨_,now.parent.data,rfl⟩,?_⟩
  intro y hy
  rw [now.fork.upperHull.handles _ hy]
  exact paths _ q.parent.level _ (slice_future K H c.heap) y hy

def OtherTree (v : Layer hs ranks d p H) (J : Rows 9) :=
  Family hs ranks ∅ d J v.other (if v.side then v.leftNode else v.rightNode)
    (pair v.leftCells v.rightCells (!v.side))

theorem close_pair {l r : Block rep} {pool : Finset ℕ}
    (q : Wire.Mounted J K d S T A B i j child leaf root)
    (index : Indexed q) (live : At d K (S∪T) root q.fork.upper) (apart : Disjoint S T)
    (left : Family hs ranks pool d J l i A)
    (right : Family hs ranks pool d J r j B)
    (one : l.lines=S) (two : r.lines=T)
    (points : out.lines=S∪T) (size : out.weight=l.weight+r.weight) (balanced : l.weight=r.weight) :
    Family hs ranks pool d K out root q.fork.upper := by
  subst S T
  exact .branch points size balanced q left right apart live index

include call all_ paths in
theorem Turn.reassemble
    (child : Family hs ranks ∅ d incoming fresh v.nodeOf Z)
    (childSet : fresh.lines=v.chosen.lines.erase p)
    (weight : fresh.weight=v.chosen.weight)
    (sibling : OtherTree v incoming)
    (lines : out.lines=v.lines.erase p)
    (amount : out.weight=v.leftBlock.weight+v.rightBlock.weight) :
    ∃A,Family hs ranks ∅ d outgoing out v.root A := by
  have at_ := child.current.extend (slice_more K v.prior s.heap)
  have hull := at_.hull
  rw [childSet] at hull
  obtain ⟨q,index,live⟩ := call.filtered all_ paths hull at_.thread
  rw [Layer.lines,Finset.erase_union_distrib] at lines
  have split := sides v
  have outside := v.outside
  refine ⟨q.fork.upper,?_⟩
  cases h : v.side
  · have one : Family hs ranks ∅ d incoming fresh v.leftNode (Left v Z) := by
      simpa [Layer.nodeOf,Left,h] using child
    have two : Family hs ranks ∅ d incoming v.rightBlock v.rightNode (Right v Z) := by
      simpa [OtherTree,Layer.other,Right,pair,h] using sibling
    refine close_pair q index live split one two ?_ ?_ lines ?_ ?_
    · simpa [Layer.chosen,h] using childSet
    · exact (Finset.erase_eq_of_notMem (by simpa [Layer.other,h] using outside)).symm
    · rw [weight];simpa [Layer.chosen,h] using amount
    · rw [weight];simpa [Layer.chosen,h] using v.balanced
  · have one : Family hs ranks ∅ d incoming v.leftBlock v.leftNode (Left v Z) := by
      simpa [OtherTree,Layer.other,Left,pair,h] using sibling
    have two : Family hs ranks ∅ d incoming fresh v.rightNode (Right v Z) := by
      simpa [Layer.nodeOf,Right,h] using child
    refine close_pair q index live split one two ?_ ?_ lines ?_ ?_
    · exact (Finset.erase_eq_of_notMem (by simpa [Layer.other,h] using outside)).symm
    · simpa [Layer.chosen,h] using childSet
    · rw [weight];simpa [Layer.chosen,h] using amount
    · rw [weight];simpa [Layer.chosen,h] using v.balanced

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
