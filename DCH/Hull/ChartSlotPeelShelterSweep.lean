module

public import DCH.Hull.ChartSlotPeelShelterHidden
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! Delete every original upper vertex from right to left, leaving the initially concealed survivors. -/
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

theorem sweep_bound (sub : T⊆S)
    (same : ∀q,q∈ps ↔ q∈T ∧ q∈vertexFinset S)
    (order : ps.Pairwise fun p q => q.1<p.1) :
    Legal T ps ∧ search T ps≤(hidden S).card*ps.length := by
  induction ps generalizing T with
  | nil => simp [Legal,search]
  | cons p ps ih =>
    obtain ⟨hit,shown⟩ := (same p).mp List.mem_cons_self
    obtain ⟨less,ordered⟩ := List.pairwise_cons.mp order
    have tail (q : Point) : q∈ps ↔ q∈T.erase p ∧ q∈vertexFinset S := by
      constructor
      · intro h
        obtain ⟨mem,vis⟩ := (same q).mp (List.mem_cons_of_mem p h)
        exact ⟨Finset.mem_erase.mpr ⟨fun eq => (less q h).ne (congrArg Prod.fst eq),mem⟩,vis⟩
      · rintro ⟨mem,vis⟩
        obtain ⟨ne,ht⟩ := Finset.mem_erase.mp mem
        exact (List.mem_cons.mp ((same q).mpr ⟨ht,vis⟩)).resolve_left ne
    have rest := (Finset.erase_subset p T).trans sub
    obtain ⟨legal,paid⟩ := ih rest tail ordered
    have bound : outstanding T p⊆hidden S := by
      intro q h
      obtain ⟨mem,above⟩ := Finset.mem_filter.mp h
      refine Finset.mem_sdiff.mpr ⟨rest mem,?_⟩
      intro hq
      exact (less q ((tail q).mpr ⟨mem,hq⟩)).not_gt (above (mem_upperChain.mpr
        (mem_vertexFinset.mp (JoinDelete.visible_in_child rest mem hq))))
    rw [Legal,search,List.length_cons,Nat.mul_succ,Nat.add_comm _ (hidden S).card]
    exact ⟨⟨mem_upperChain.mpr (mem_vertexFinset.mp
      (JoinDelete.visible_in_child sub hit shown)),legal⟩,
      Nat.add_le_add (Finset.card_le_card (pending_subset.trans bound)) paid⟩

theorem sweep (a : LinkedState hs ranks d frame node) :
    let requests := (UpperChain a.lines).reverse
    ∃b work peak,Many hs ranks d frame node a requests b work peak ∧ b.lines=hidden a.lines ∧
      work+b.funds+13144*outputLength a.lines requests+7700*requests.length+400*peak ≤
      a.funds+2240*(hidden a.lines).card*requests.length+400*a.mem.size := by
  let requests := (UpperChain a.lines).reverse
  have same (q : Point) : q∈requests ↔ q∈a.lines ∧ q∈vertexFinset a.lines := by
    rw [show requests=(UpperChain a.lines).reverse from rfl,List.mem_reverse,
      mem_upperChain,mem_vertexFinset]
    exact ⟨fun h => ⟨upperVertices_subset _ h,h⟩,And.right⟩
  have order : requests.Pairwise (fun p q => q.1<p.1) :=
    List.pairwise_reverse.mpr (upperChain_increasing a.lines)
  obtain ⟨legal,paid⟩ := sweep_bound (Finset.Subset.refl _) same order
  obtain ⟨b,work,peak,run⟩ := sequence a legal
  refine ⟨b,work,peak,run,?_,?_⟩
  · rw [run.result.1]
    unfold hidden
    congr 1
    ext q
    rw [List.mem_toFinset,same]
    exact ⟨And.right,fun h => ⟨upperVertices_subset _ (mem_vertexFinset.mp h),h⟩⟩
  rw [Nat.mul_assoc 2240]
  exact run.bill.trans (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2240 paid) _) _)

end LinkedState

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
