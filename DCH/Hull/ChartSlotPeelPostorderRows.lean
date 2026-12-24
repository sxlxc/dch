module

public import DCH.Hull.ChartSlotPeelPostorderHistory
public import DCH.Hull.ChartSlotPeelMintPair
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! A single postfix stream on six-word rows builds arbitrarily deep primary trees.
Each entry uses its last three words for the result pointer, the stack link and the base handle. -/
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

open Peeling
variable {r : Block rep} {src_ dst_ : Lift.Host 16}
local notation "indexJoin" => Prepare.Operand.Index.join

variable {a₀ b₀ : LinkedState hs ranks d frame node}

namespace Postorder
open Descent (Fragment Program)
open Cleanup (frame_read)
variable {p q : Point} {ps qs : List Point} {fr : Rows 6}
  {row : Slot.Row} {tail prev : Word} {peak cost len level : ℕ}
variable {idx lhs rhs : ℕ} {cells used : Finset ℕ} {addr : Point → ℕ}
    {e_ : JoinDelete.Physical.Directory}
open LinkedState (Many Legal outputLength search)
theorem Tape.transfer (tape : Tape frame addr n ps i tail j cells)
    {other : Point → ℕ} (same : ∀x∈ps,other x=addr x)
    (eq : ∀u∈cells,fr.lookup u=frame.lookup u) : Tape fr other n ps i tail j cells := by
  induction tape with
  | @tip x _ entry =>
    have h := same x List.mem_cons_self
    rw [←h]
    obtain ⟨r,a,read⟩ := entry.read
    exact .tip ⟨r,by rw [h];exact (eq _ (by simp)).trans a,read⟩
  | fork _ _ dis fresh cmd left right =>
    obtain ⟨r,a,read⟩ := cmd.read
    refine .fork (left ?_ ?_) (right ?_ ?_) dis fresh
      ⟨r,(eq _ (Finset.mem_insert_self ..)).trans a,read⟩
    · exact fun x hx => same x (List.mem_append_left _ hx)
    · exact fun u hu => eq u (Finset.mem_insert_of_mem (Finset.mem_union_left _ hu))
    · exact fun x hx => same x (List.mem_append_right _ hx)
    exact fun u hu => eq u (Finset.mem_insert_of_mem (Finset.mem_union_right _ hu))

def rowOf (x y t : Word) : Slot.Row :=
  fun i => if i=0 then x else if i=1 then y else if i=2 then t else .nil

def Added (frame fr : Rows 6) (cells : Finset ℕ) :=
  fr.keys=frame.keys∪cells ∧ Disjoint frame.keys cells ∧ ∀i∈frame.keys,fr.lookup i=frame.lookup i

theorem attach (frame : Rows 6) (x y t : Word) : ∃f i,Added frame f {i} ∧ Entry f i x y t := by
  obtain ⟨a,fresh⟩ := Infinite.exists_notMem_finset frame.keys
  refine ⟨frame.insert a (rowOf x y t),a,⟨?_,?_,?_⟩,⟨_,Finmap.lookup_insert _,rfl,rfl,rfl⟩⟩
  · ext k;simp [Finmap.mem_keys,Finmap.mem_insert]
  · simpa using fresh
  intro i h
  exact Finmap.lookup_insert_of_ne _ (fun hi => fresh (hi ▸ h))

theorem Added.sub (a : Added frame fr cells) : frame.keys⊆fr.keys :=
  a.1.symm ▸ Finset.subset_union_left

theorem Added.here (a : Added frame fr cells) : cells⊆fr.keys :=
  a.1.symm ▸ Finset.subset_union_right

theorem Added.next {g : Rows 6} (a : Added frame fr cells) (b : Added fr g used) :
    Added frame g (cells∪used) :=
  ⟨by rw [b.1,a.1,Finset.union_assoc],
    Finset.disjoint_union_right.mpr ⟨a.2.1,Disjoint.mono_left a.sub b.2.1⟩,
    fun i hi => (b.2.2 i (a.sub hi)).trans (a.2.2 i hi)⟩


end Postorder
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
