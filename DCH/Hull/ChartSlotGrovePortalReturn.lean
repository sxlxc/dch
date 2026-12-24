module

public import DCH.Hull.ChartSlotGrovePortalEntry
public import DCH.Hull.ChartSlotGroveIndexJoin
import Mathlib.Tactic

/-! Every point of the repaired hull has a full vertical path in the returned physical heap. The claim applies to the actual shipment, including its two packed rows per external report vertex. -/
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

open Prepare (OutsideTree HeaderFields TaggedRow chain_payload)
open Merger.Physical (Base)
open JoinDelete.Physical.JoinFork (extends_mem)
variable {pt : Point}

theorem Layer.privateHeaders (v : Layer hs ranks d p H) : HeaderFields v :=
  ⟨v.index.lower_zero,v.index.upper_zero,v.index.lower_empty,v.index.upper_empty⟩

theorem Trail.layout (tr : Trail hs ranks d p H node x (n+1) S) :
    Prepare.Operand.Index.Layout H node := by
  cases tr with
  | more v _ =>
    exact Prepare.Operand.Index.layout v.pair v.lhs.current.thread v.rhs.current.thread
      v.lhs.layout v.rhs.layout v.index.current

variable {xs : List (Finset Point)} {work : ℕ}

theorem Prepare.Operand.Index.Journey.paths
    (journey : Prepare.Operand.Index.Journey hs ranks d p H node x S n s u J xs work)
    (trail : Trail hs ranks d p H node x (n+1) S) : Prepare.LinkedAt J node :=
  journey.localReturn (fun v => v.privateHeaders) trail.layout

theorem Upward.Shipment.paths
    (receipt : Upward.Shipment hs ranks d p H node x S n s u J xs work)
    (trail : Trail hs ranks d p H node x (n+1) S) : Prepare.LinkedAt J node := by
  obtain ⟨t,L,_,journey,more,_⟩ := receipt.stage
  obtain ⟨_,_,_,th,_⟩ := journey.output.rows
  exact (journey.paths trail).extend th more

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
