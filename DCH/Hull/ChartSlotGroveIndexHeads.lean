module

public import DCH.Hull.ChartSlotGroveIndexHeaders
import Mathlib.Tactic

/-! The lower level, upper level and empty extractor retain their exact directory rows. -/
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

variable {lo up : Point → ℕ} {pre post lhs rhs : List Vertex}
  (res : Resolved v w s u skipped) (put : Patched v w s u t X Y lo up pre post lhs rhs K)
  (scan : Scanned t.heap c.heap (X++Y))

include res put scan

theorem kept_leaf : JoinFork.EmptyLeaf c.heap v.leaf := by
  have prior : shield v s v.leaf :=
    ⟨pending_live res.old (v.pair.header (by simp)),header_private v (by simp)⟩
  have fresh := put.input.returned.fresh v.leaf prior
  have apart : v.leaf∉publicNodes v := by
    have distinct := v.pair.fork.ownsNodes.1
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at distinct
    have off := v.pair.fork.headerApart (show v.leaf∈[v.root,v.child,v.leaf] by simp)
    rw [List.map_append] at off
    simp only [publicNodes,SingletonEdit.Upper.scope,List.mem_append,List.mem_cons]
    exact not_or.mpr ⟨not_or.mpr ⟨Ne.symm distinct.2.1,
      fun h => off (List.mem_append_left _ h)⟩,
      not_or.mpr ⟨Ne.symm distinct.1.2,fun h => off (List.mem_append_right _ h)⟩⟩
  rw [publicNodes,put.input.bottom,put.input.top] at apart
  have bot := put.lower.away v.leaf (fun h => apart (List.mem_append_left _ h))
    (fun h => fresh (List.mem_append_left _ h))
  have top := put.upper.away v.leaf (fun h => apart (List.mem_append_right _ h))
    (fun h => fresh (List.mem_append_right _ h))
  have data : u.heap.lookup v.leaf=some JoinFork.emptyRow :=
    (res.frame prior.1 prior.2).trans
      ((res.old.header (by simp)).trans v.pair.extractor.header)
  constructor
  rw [scan.2.1 _ (by rw [List.map_append];exact fresh)]
  apply Merger.Physical.SharedHandle.Creation.lookup_of_fields
  intro f
  exact (top f).trans ((bot f).trans (Option.map_eq_some_iff.mpr ⟨_,data,rfl⟩))

theorem kept_roots
    (scratch : Wire.word c.heap v.child 7=Wire.word H v.child 7 ∧
      Wire.word c.heap v.root 7=Wire.word H v.root 7) :
    JoinLevel.Root c.heap v.child v.pair.fork.childDir v.leftNode v.rightNode (pre++X++post) ∧
    JoinLevel.Root c.heap v.root v.pair.fork.topDir v.child v.leaf (lhs++Y++rhs) :=
  ⟨keep_level res put scan res.old.lowerLevel put.both.1
      (List.mem_append_left _ List.mem_cons_self) (by simp) scratch.1,
    keep_level res put scan res.old.parent put.both.2
      (List.mem_append_right _ List.mem_cons_self) (by simp) scratch.2⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
