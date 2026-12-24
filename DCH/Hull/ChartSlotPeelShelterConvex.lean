module

public import DCH.Hull.ChartSlotPeelShelterSweep
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! After physical initialization any deletion order on a fully exposed block consumes only stored credit. -/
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

def Exposed (S : Finset Point) := ∀q∈S,q∈vertexFinset S

theorem Exposed.subset (convex : Exposed S) (sub : T⊆S) : Exposed T :=
  fun _ hx => JoinDelete.visible_in_child sub hx (convex _ (sub hx))

theorem Exposed.order (convex : Exposed S) (nd : ps.Nodup) (sub : ps.toFinset⊆S) :
    Legal S ps ∧ search S ps=0 := by
  induction ps generalizing S with
  | nil => simp [search,Legal]
  | cons p ps ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    have mem : p∈S := sub (List.mem_toFinset.mpr List.mem_cons_self)
    have rest : ps.toFinset⊆S.erase p := by
      intro q hq
      have hit := List.mem_toFinset.mp hq
      exact Finset.mem_erase.mpr ⟨fun eq => fresh (eq ▸ hit),
        sub (List.mem_toFinset.mpr (List.mem_cons_of_mem _ hit))⟩
    obtain ⟨legal,zero⟩ := ih (convex.subset (Finset.erase_subset p S)) unique rest
    unfold Exposed at convex
    rw [search,Legal,pendingSet,ite_eq_left convex,Finset.card_empty,zero]
    exact ⟨⟨mem_upperChain.mpr (mem_vertexFinset.mp (convex p mem)),legal⟩,rfl⟩

theorem exposed_history (a : LinkedState hs ranks d frame node) (convex : Exposed a.lines)
    (nd : ps.Nodup) (sub : ps.toFinset⊆a.lines) :
    ∃b work peak,Many hs ranks d frame node a ps b work peak ∧
      b.lines=a.lines\ps.toFinset ∧ Exposed b.lines ∧
      work+b.funds+13144*outputLength a.lines ps+7700*ps.length+400*peak ≤
      a.funds+400*a.mem.size := by
  obtain ⟨legal,zero⟩ := convex.order nd sub
  obtain ⟨b,work,peak,run⟩ := sequence a legal
  refine ⟨b,work,peak,run,run.result.1,convex.subset ?_,?_⟩
  · rw [run.result.1]
    exact Finset.sdiff_subset
  simpa only [zero,mul_zero,add_zero] using run.bill

end LinkedState

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
