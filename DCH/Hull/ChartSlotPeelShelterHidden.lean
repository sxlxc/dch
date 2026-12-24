module

public import DCH.Hull.ChartSlotPeelShelterMany
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! A linear bound for entire histories in which the concealed and right-hand sets stay small. -/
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
variable {funds held leftCash rightCash reserve : ℕ}

namespace LinkedState

variable {a₀ b₀ : LinkedState hs ranks d frame node}
variable {ps : List Point}

def front (R : Finset Point) (p : Point) := (R.erase p).filter (fun q => p.1<q.1)
def hidden (R : Finset Point) := R\vertexFinset R

theorem outstanding_bound (R : Finset Point) (p : Point) :
    (pendingSet R p).card≤(hidden (R.erase p)).card+(front R p).card := by
  apply le_trans (Finset.card_le_card pending_subset)
  apply le_trans _ (Finset.card_union_le (hidden (R.erase p)) (front R p))
  apply Finset.card_le_card
  intro q h
  obtain ⟨hit,larger⟩ := Finset.mem_filter.mp h
  by_cases visible : q∈vertexFinset (R.erase p)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hit,larger (mem_upperChain.mpr (mem_vertexFinset.mp visible))⟩)
  exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hit,visible⟩)

theorem hidden_mono (sub : T⊆S) : hidden T⊆hidden S := by
  intro q h
  obtain ⟨hit,off⟩ := Finset.mem_sdiff.mp h
  exact Finset.mem_sdiff.mpr ⟨sub hit,fun v => off (JoinDelete.visible_in_child sub hit v)⟩

def NearRight (bound : ℕ) : Finset Point → List Point → Prop
  | _,[] => True
  | R,p::ps => (front R p).card≤bound ∧ NearRight bound (R.erase p) ps

theorem search_bound (side : NearRight i S ps) : search S ps≤((hidden S).card+i)*ps.length := by
  induction ps generalizing S with
  | nil => simp [search]
  | cons p ps ih =>
    rw [NearRight] at side
    rw [search,List.length_cons,Nat.mul_succ,add_comm _ ((hidden S).card+i)]
    have mono := Finset.card_le_card (hidden_mono (Finset.erase_subset p S))
    exact Nat.add_le_add ((outstanding_bound S p).trans (Nat.add_le_add mono side.1))
      ((ih side.2).trans (Nat.mul_le_mul_right ps.length (Nat.add_le_add_right mono _)))

theorem Many.near_right
    (run : Many hs ranks d frame node a₀ ps b₀ work j)
    (side : NearRight i a₀.lines ps) :
    work+b₀.funds+13144*outputLength a₀.lines ps+7700*ps.length+400*j ≤
      a₀.funds+2240*((hidden a₀.lines).card+i)*ps.length+400*a₀.mem.size := by
  rw [Nat.mul_assoc 2240]
  exact run.bill.trans (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2240 (search_bound side)) _) _)

end LinkedState

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
