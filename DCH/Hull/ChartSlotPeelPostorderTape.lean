module

public import DCH.Hull.ChartSlotPeelPostorderFork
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

inductive Tape (frame : Rows 6) (addr : Point → ℕ) :
    ℕ → List Point → ℕ → Word → ℕ → Finset ℕ → Prop
  | tip {x : Point} {t : Word} (entry : Entry frame (addr x) (.scalar x.1) (.scalar x.2) t) :
      Tape frame addr 0 [x] (addr x) t (addr x) {addr x}
  | fork {n : ℕ} {ps qs : List Point} {i j l r h : ℕ} {t : Word} {U V : Finset ℕ} (left : Tape frame addr n ps i (.ptr j) l U)
      (right : Tape frame addr n qs j (.ptr h) r V)
      (separate : Disjoint U V) (fresh : h∉U∪V)
      (entry : Entry frame h .nil .nil t) :
      Tape frame addr (n+1) (ps++qs) i t h (insert h (U∪V))

theorem Tape.last (tape : Tape frame addr n ps i tail j cells) : j∈cells := by
  cases tape <;> simp

theorem Tape.leaves (tape : Tape frame addr n ps i tail j cells)
    (mem : p∈ps) : addr p∈cells := by
  induction tape with
  | tip => simp [List.mem_singleton.mp mem]
  | fork _ _ _ _ _ l r =>
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union.mpr ((List.mem_append.mp mem).imp l r)

theorem Entry.keep {x y : Word} (entry : Entry frame i x y tail)
    (held : Retains frame fr used) (off : i∉used) : Entry fr i x y tail := by
  obtain ⟨r,h,rest⟩ := entry.read
  exact ⟨_,(held.off i off).trans h,rest⟩

theorem Top.keep (top : Top frame i node prev lo) (held : Retains frame fr used)
    (off : i∉used) : Top fr i node prev lo := by
  obtain ⟨r,h,rest⟩ := top.read
  exact ⟨_,(held.off i off).trans h,rest⟩

theorem Tape.keep (tape : Tape frame addr n ps i tail j cells)
    (held : Retains frame fr used) (dis : Disjoint cells used) :
    Tape fr addr n ps i tail j cells := by
  induction tape with
  | tip cmd => exact .tip (cmd.keep held (Finset.disjoint_left.mp dis (by simp)))
  | fork _ _ apart fresh cmd l r =>
    obtain ⟨off,sub⟩ := Finset.disjoint_insert_left.mp dis
    obtain ⟨ld,rd⟩ := Finset.disjoint_union_left.mp sub
    exact .fork (l ld) (r rd) apart fresh (cmd.keep held off)

theorem Retains.chain {g : Rows 6} (a : Retains frame fr cells) (b : Retains fr g used) :
    Retains frame g (cells∪used) := by
  refine ⟨?_,b.same.trans a.same⟩
  intro i hi
  exact (b.off i (fun h => hi (Finset.mem_union_right _ h))).trans
    (a.off i (fun h => hi (Finset.mem_union_left _ h)))

def Returned (frame : Rows 6) (addr : Point → ℕ) (d : JoinDelete.Physical.Directory)
    (ps : List Point) := ∀p∈ps,∃r,frame.lookup (addr p)=some r ∧ r 5=.ptr (d.base p)


end Postorder
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
