module

public import DCH.Hull.ChartSlotGrovePortalPatch
import Mathlib.Tactic

/-! Recover fields on retained occurrences and the counted headers of both returned chains. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open SingletonEdit (Counted)
open SingletonEdit.Upper (scope)
open SingletonEdit.Patch (Installed)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload firstWord ptr headAddr)
open Merger.Physical.SharedHandle (base_copy)

variable {pre post Xs Ys : List Merger.Physical.Cell} {ls : List Point}


variable {Y E F : List Merger.Physical.Cell} {pt : Point}

open Merger.Physical.SharedHandle.Retained (read_live)

variable {c : Store 16 9}
open Wire (Scanned)
open ReturnLinks (Paired)
variable (done_ : Patched v w s u t X Y loc name A B E F K)
    (res : Resolved v w s u skipped) (scan : Scanned t.heap c.heap (X++Y))

theorem level_ancestor (level : SingletonEdit.Counted H node X)
    (owned : ∀y∈X,Wire.word H y.addr 2=some (.ptr node)) (mem : x∈X) : Ancestor H node := by
  cases X with
  | nil => cases mem
  | cons y ys =>
    exact ⟨⟨y.addr,y.base,Wire.thread_head level.chain,
      Wire.current level.chain.cells owned List.mem_cons_self⟩,⟨(y::ys).length,level.count⟩⟩

include done_ res scan in
theorem public_field (hi : i∈publicNodes v) (cell : i∈(v.pair.fork.lower++v.pair.fork.upper).map Merger.Physical.Cell.addr) {f : Fin 9} (field : f=2 ∨ f=5) :
    Wire.word c.heap i f=Wire.word H i f := by
  have ne : f≠1 ∧ f≠8 ∧ f≠7 ∧ f≠4 := by rcases field with rfl|rfl <;> decide
  have off := done_.input.returned.fresh _ (shield_prior res.old hi)
  have before := (active_rows res _ hi f).trans (res.old.records i (categories v hi).1 f (.inl ne.2.2.2))
  have current : Wire.word c.heap i f=Wire.word t.heap i f := by
    rw [Wire.word,FingerTree.Code.read,scan.2.1 i (by rw [List.map_append];exact off)];rfl
  refine current.trans ((done_.upper.same _ _ ne.1 ne.2.1 ne.2.2.1 ?_ (.inr ne.2.2.2)).trans
    ((done_.lower.same _ _ ne.1 ne.2.1 ne.2.2.1 ?_ (.inr ne.2.2.2)).trans before))
  · exact .inl (fun eq => v.pair.fork.headerApart (by simp [eq]) cell)
  · exact .inl (fun eq => v.pair.fork.headerApart (by simp [eq]) cell)

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
