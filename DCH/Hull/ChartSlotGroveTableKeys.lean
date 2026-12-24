module

public import DCH.Hull.ChartSlotGroveTableReturn
import Mathlib.Tactic

/-! Addresses present at entry stay allocated throughout the packed deletion. This lets the controller reuse each retained register without a fresh lookup. -/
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
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open SingletonEdit.Join (potential)


open Merger.Physical.SourceSplice (firstWord headAddr ptr)
open JoinDelete.Physical
variable {v : Layer hs ranks d p H} {src dst : ExtractorMove.Mem} {back : Word}

namespace Upward
open PointerMachine.RecordFields
open JoinDelete.ReplyPath (Pending volume remaining balance credit reply)
variable {bad : List Point} {work : ℕ} {mid : ExtractorMove.Mem} {xs : List (Finset Point)}

open FingerTree.Code.Flow

theorem growing_keys {R F : ℕ} {P : Routine R F} {s t : Store R F} {work peak : ℕ}
    (run : P.Runs s t work peak) (ok : Growing P) : s.heap.keys ⊆ t.heap.keys := by
  suffices ∀{a b : P.machine.State} {n p},Trace P.machine a b n p →
      a.heap.keys ⊆ b.heap.keys by
    obtain ⟨_,_,walk⟩ := run
    exact this walk
  intro a b n p walk
  induction walk with
  | refl => exact Finset.Subset.refl _
  | weaken _ _ _ ih => exact ih
  | @step a b _ _ _ step _ ih =>
    apply Finset.Subset.trans _ ih
    have safe : Allowed true (P.code a.pc) := ok _
    by_cases alloc : ∃r n,P.code a.pc=.alloc r n
    · obtain ⟨r,n,op⟩ := alloc
      simp [PointerMachine.step,op] at step
      subst b
      exact fun i hi => Finmap.mem_insert.mpr (.inr hi)
    have plain : Arena.Plain (P.code a.pc) := by
      cases op : P.code a.pc <;> simp_all [Arena.Plain,Allowed]
    rw [Arena.ordinary_keys step plain]

end Upward

namespace Prepare.Operand.Index
variable {work : ℕ} {xs : List (Finset Point)}

theorem Journey.keys (journey : Journey hs ranks d p H node x S n s u J xs work) :
    H.keys ⊆ J.keys := by
  obtain ⟨t,L,K,e,ys,cost,step_,sent,_,_⟩ := journey.path
  obtain ⟨dst,go,_,g,image,fixed⟩ := sent.trace
  have sub := Upward.growing_keys go finish_growing
  intro i hi
  have before := step_.keys hi
  exact fixed i before ▸ image.member (sub before)

end Prepare.Operand.Index

namespace Upward
variable {work : ℕ} {xs : List (Finset Point)}

theorem Shipment.keys (receipt : Shipment hs ranks d p H node x S n s u J xs work) :
    H.keys ⊆ J.keys := by
  obtain ⟨_,_,_,journey,more,_⟩ := receipt.stage
  exact fun _ h => JoinDelete.Physical.JoinFork.extends_mem more (journey.keys h)

end Upward

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
