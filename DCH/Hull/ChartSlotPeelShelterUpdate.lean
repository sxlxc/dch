module

public import DCH.Hull.ChartSlotPeelShelterClimb
import Mathlib.Tactic

/-! The first repair establishes a resident pair. All later repairs can use its live links directly. -/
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


variable {D : Rows 9}

theorem Went.update (run : Went v w s c skipped)
    (active : From v.prior s.heap v.nodeOf p)
    (scratch : Wire.word c.heap v.child 7=Wire.word H v.child 7 ∧
      Wire.word c.heap v.root 7=Wire.word H v.root 7)
    (childHull : JoinVisibility.HullList d s.heap (v.chosen.lines.erase p) Z)
    (rows : Thread s.heap v.nodeOf Z) (prior : Extends D s.heap)
    (away : ∀i∈v.pair.issued.ownedRows,i∉D.keys) :
    ∃q : Wire.Mounted D c.heap d left_ right_ (Left v Z) (Right v Z)
      v.leftNode v.rightNode v.child v.leaf v.root, Indexed q ∧ Online q ∧
      ∀i∈q.fork.ownedRows,i∈s.heap.keys → i∈v.pair.issued.ownedRows := by
  obtain ⟨W,a,t,b,u,e,X,Y,P,Q,U,V,loc,name,lo,up,pre,post,lhs,rhs,R,
    th,_,more,res,low,heap,high,carry,put,scan,links,below,saved⟩ :=
      run.cache_pair
  obtain rfl := same_cells th rows
  have enter : Extends D a.heap := fun _ _ rd => more _ _ (prior _ _ rd)
  have live := active _ v.selected_tree.current.thread _ th
  obtain ⟨q,index,linked,_,_,old⟩ := remounted_online res put scan enter away low heap high carry
    (child_layout childHull) live links below saved scratch
  exact ⟨q,index,linked,fun i hi h => old i hi (JoinFork.extends_mem more h)⟩


theorem Turn.active_again {n : ℕ}
    (call : Turn (K:=K) (node:=node) (x:=x) (S:=S) (n:=n) v w s c skipped)
    (childHull : JoinVisibility.HullList d s.heap (v.chosen.lines.erase p) Z)
    (rows : Thread s.heap v.nodeOf Z) (prior : Extends D s.heap)
    (away : ∀i∈v.pair.issued.ownedRows,i∉D.keys) :
    ∃q : Wire.Mounted D c.heap d left_ right_ (Left v Z) (Right v Z)
      v.leftNode v.rightNode v.child v.leaf v.root, Indexed q ∧ Online q ∧
      ∀i∈q.fork.ownedRows,i∈s.heap.keys → i∈v.pair.issued.ownedRows :=
  call.toWent.update call.surviving call.scratch childHull rows prior away

theorem fast_return (linked : Online v.pair) (pending : Dormant v s.heap w)
    (curr : s.reg 8=.ptr v.y.addr) (win : Window d p v.chosen.lines v.nodeOf s)
    (active : From v.prior s.heap v.nodeOf p) (old : Old v)
    (childHull : JoinVisibility.HullList d s.heap (v.chosen.lines.erase p) Z)
    (rows : Thread s.heap v.nodeOf Z) (prior : Extends D s.heap)
    (away : ∀i∈v.pair.issued.ownedRows,i∉D.keys) :
    ∃skip c,(fastClimb false).Runs s c (fastCharge v skip) c.size ∧ Went v w s c skip ∧
      ∃q : Wire.Mounted D c.heap d left_ right_ (Left v Z) (Right v Z)
        v.leftNode v.rightNode v.child v.leaf v.root, Indexed q ∧ Online q ∧
        ∀i∈q.fork.ownedRows,i∈s.heap.keys → i∈v.pair.issued.ownedRows := by
  obtain ⟨skip,c,run,returned⟩ :=
    fastClimb_runs (shortcut:=false) (by simp) linked pending curr win (active _ v.selected_tree.current.thread) old
  have scratch := fast_scratch (shortcut:=false) (by simp) linked pending curr win active old run
  exact ⟨_,_,run,returned,returned.update active scratch childHull rows prior away⟩


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
