module

public import DCH.Hull.ChartSlotPeelShelterShipment
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! Only hidden points and points strictly to the right of the deletion can incur a search debit. -/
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


variable {l : Block rep}
open JoinDelete.Physical.JoinFork (extends_mem)
variable {work : ℕ} {xs : List (Finset Point)}

open Descent (Machine Untouched marker Search)
open Lift (Kept)
open SingletonEdit.Join (potential)
variable {src dst end_ : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {e : Destination hs ranks d p K}

open Upward (reports)

open Upward (price prepaid activation)
open JoinDelete.ReplyPath (remaining credit balance)
variable {coins : ℕ} {a₁ a₂ : ExtractorMove.Mem}

open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}
open Compact.Zig.Trim (Receipt)

theorem strict_skip {bad : List Point} {q : Point}
    (bill : Receipt v.before v.side p (packet v.chosen.lines p) bad)
    (hq : q∈bad) (visible : q∈UpperChain (v.lines.erase p)) : p.1<q.1 := by
  have off := bill.bound.2.2 q hq
  rw [v.lower.2.1,v.lower.2.2.2.2] at off
  have old : q∈UpperChain v.lines := by
    by_contra h
    exact off (List.mem_filter.mpr ⟨visible,decide_eq_true h⟩)
  rcases bill with ⟨_,rfl⟩|⟨_,_,_,left,right,rest,_,cut,walk,rfl⟩
  · contradiction
  have order := upperChain_increasing v.lines
  rw [Layer.before,JoinDelete.inputsAt_visible] at cut
  change UpperChain v.lines=left++p::right at cut
  rw [cut] at order old
  have live := (walk.opposing q hq).2.2
  have right_ := (List.mem_append.mp old).resolve_left
    (Compact.Zig.before_hidden live (List.pairwise_append.mp order).1)
  have ne : q≠p := (Finset.mem_erase.mp (upperVertices_subset _ (mem_upperChain.mp visible))).1
  exact (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 _
    ((List.mem_cons.mp right_).resolve_left ne)

def outstanding (S : Finset Point) (p : Point) :=
  (S.erase p).filter fun q => q∈UpperChain (S.erase p) → p.1<q.1

theorem above_skip {bad : List Point} {q : Point}
    (bill : Receipt v.before v.side p (packet v.chosen.lines p) bad)
    (sub : v.lines⊆S) (hq : q∈bad) : q∈outstanding S p := by
  have layer : q∈v.lines.erase p := by
    have hit := (Layer.skipped bill).2.1 q hq
    rw [←v.sides]
    exact Finset.mem_erase.mpr ⟨fun eq => v.outside (eq ▸ hit),Finset.mem_union_right _ hit⟩
  have included : v.lines.erase p⊆S.erase p := Finset.erase_subset_erase p sub
  refine Finset.mem_filter.mpr ⟨included layer,?_⟩
  intro visible
  exact strict_skip bill hq (mem_upperChain.mpr (mem_vertexFinset.mp
    (JoinDelete.visible_in_child included layer (mem_vertexFinset.mpr (mem_upperChain.mp visible)))))

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
