module

public import DCH.Hull.ChartSlotGroveIndexRebuild
import Mathlib.Tactic

/-! The physical state after one turn represents a new pair of mergers, ready for the next return or descent. -/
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

local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)

variable {n : ℕ} {D : Rows 9}
  (call : Turn (K:=K) (node:=node) (x:=x) (S:=S) (n:=n) v w s c skipped)
  (childHull : JoinVisibility.HullList d s.heap (v.chosen.lines.erase p) Z)
  (rows : Thread s.heap v.nodeOf Z) (prior : Extends D s.heap)
  (away : ∀i∈v.pair.issued.ownedRows,i∉D.keys)

include call childHull rows prior away

/-- Every old row of the rebuilt two-level object comes from this same
object. New rows belong to the exact execution of the returning turn. -/
theorem Turn.remount_detail :
    ∃q : Wire.Mounted D c.heap d left_ right_ (Left v Z) (Right v Z)
      v.leftNode v.rightNode v.child v.leaf v.root, Indexed q ∧
      ∀i∈q.fork.ownedRows,i∈s.heap.keys → i∈v.pair.issued.ownedRows := by
  obtain ⟨W,a,t,b,u,e,X,Y,P,Q,U,V,loc,name,lo,up,pre,post,lhs,rhs,R,
    th,_,more,res,low,heap,high,carry,put,scan,links,below,saved⟩ :=
      call.toWent.cache_pair
  obtain rfl := same_cells th rows
  have enter : Extends D a.heap := fun _ _ rd => more _ _ (prior _ _ rd)
  have live := call.surviving _ v.selected_tree.current.thread _ th
  obtain ⟨q,index,_,_,old⟩ := remounted res put scan enter away low heap high carry
    (child_layout childHull) live links below saved call.scratch
  exact ⟨q,index,fun i hi h => old i hi (JoinFork.extends_mem more h)⟩

/-- Close a full indexed upward step with the actual new child hull and
the original sibling. The remounted pair retains all private anchors. -/
theorem Turn.remount :
    ∃q : Wire.Mounted D c.heap d left_ right_ (Left v Z) (Right v Z)
      v.leftNode v.rightNode v.child v.leaf v.root, Indexed q := by
  obtain ⟨q,index,_⟩ := call.remount_detail childHull rows prior away
  exact ⟨q,index⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
