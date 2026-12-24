module

public import DCH.Hull.ChartSlotPeelShelterProbe
import Mathlib.Tactic

/-! The two source counts suffice to prove an empty merger report. -/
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

def NoChange (v : Layer hs ranks d p H) :=
  (UpperChain (v.leftBlock.lines.erase p)).length+(UpperChain (v.rightBlock.lines.erase p)).length+1=(UpperChain v.lines).length

def liable (v : Layer hs ranks d p H) (bad : List Point) :=
  if NoChange v then [] else bad

theorem no_change (same : NoChange v) : packet v.lines p=[] := by
  have count := Merger.Physical.SharedHandle.Creation.visible_length (JoinDelete.inputsAt false left_ right_)
  rw [JoinDelete.inputsAt_visible,←Finset.erase_union_distrib] at count
  change (UpperChain (v.lines.erase p)).length≤
    (UpperChain left_).length+(UpperChain right_).length at count
  obtain ⟨pre,post,cut⟩ := List.append_of_mem v.hit
  have after_ := (JoinDelete.ReplyPath.deletion v.lines p).splice cut
  change UpperChain (v.lines.erase p)=pre++packet v.lines p++post at after_
  rw [after_,List.length_append,List.length_append] at count
  unfold NoChange at same
  rw [cut,List.length_append,List.length_cons] at same
  exact List.eq_nil_of_length_eq_zero (by omega)

theorem no_concealed (all_ : ∀q∈v.lines,q∈vertexFinset v.lines) : NoChange v := by
  have full {X : Finset Point} (sub : X⊆v.lines) : (UpperChain X).length=X.card := by
    rw [JoinDelete.chain_length]
    exact congrArg Finset.card (Finset.Subset.antisymm
      (fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h))
      (fun q h => JoinDelete.visible_in_child sub h (all_ _ (sub h))))
  unfold NoChange
  rw [full ((Finset.erase_subset _ _).trans Finset.subset_union_left),
    full ((Finset.erase_subset _ _).trans Finset.subset_union_right),
    full (Finset.Subset.refl _),←Finset.card_union_of_disjoint (sides v),
    ←Finset.erase_union_distrib]
  exact Finset.card_erase_add_one (upperVertices_subset _ (mem_upperChain.mp v.hit))

theorem cold_cost (bill : Compact.Zig.Trim.Receipt v.before v.side p (packet v.chosen.lines p) skipped)
    (lim : 392*(UpperChain v.lines).length≤pendingCredit v.pair+392) :
    72*(UpperChain v.lines).length+320*skipped.length ≤
      pendingCredit v.pair+72+320*(liable v skipped).length := by
  unfold liable
  split
  next same =>
    have limit := bill.limit
    rw [←v.ordered] at limit
    have le : skipped.length≤(UpperChain v.other.lines).length := by
      cases h : v.side <;> rw [h] at limit <;> exact limit
    have outside := v.outside
    unfold NoChange at same
    unfold Layer.other at outside le
    cases h : v.side <;> rw [h] at outside le
    · change p∉v.rightBlock.lines at outside
      change skipped.length≤(UpperChain v.rightBlock.lines).length at le
      rw [Finset.erase_eq_of_notMem outside] at same
      omega
    change p∉v.leftBlock.lines at outside
    change skipped.length≤(UpperChain v.leftBlock.lines).length at le
    rw [Finset.erase_eq_of_notMem outside] at same
    omega
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
