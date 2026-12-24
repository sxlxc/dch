module

public import DCH.Hull.ChartSlotPeelShelterRevised
public import DCH.Hull.ChartSlotGroveIndexTracked

public import DCH.Hull.ChartSlotGrovePortalLoop
import Mathlib.Tactic

/-! The guarded count test reads exactly the stored child headers, including a terminal with zero survivors. -/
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


variable {L D : Rows 9} {n : ℕ} {out prior : Block rep} {z : Vertex}
  {Sound : Rows 9 → Rows 9 → Finset Point → Prop}


open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}
theorem forecast_ready
    (child : InstalledEdit hs ranks d p K v.prior J v.nodeOf v.chosen leftCash)
    (other : OtherInstalled v (slice K v.prior J) rightCash) :
    CountPair v J := by
  have labelled {l : Block rep} {i : ℕ} {A : List Vertex} {fuel : ℕ}
      (tree : InstalledTree hs ranks d (slice K v.prior J) l i A fuel) :
      CountWord J i l.lines := by
    have current := tree.family.current.extend (slice_more K v.prior J)
    have count : A.length=(UpperChain l.lines).length := by
      simpa using congrArg List.length current.hull.points
    unfold CountWord
    rw [←count]
    exact current.count
  obtain ⟨_,tree⟩ := child
  have one := labelled tree
  have two := labelled other
  have eq : ((BlockState.primary hs).erase v.chosen p).ret.lines=v.chosen.lines.erase p :=
    (BlockState.eraseCall hs v.chosen p).property.set_eq v.selected_point
  rw [eq] at one
  have outside := v.outside
  rw [←Finset.erase_eq_of_notMem outside] at two
  unfold Layer.chosen Layer.nodeOf at one
  unfold Layer.other at two
  cases h : v.side <;> rw [h] at one two
  · exact ⟨one,two⟩
  exact ⟨two,one⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
