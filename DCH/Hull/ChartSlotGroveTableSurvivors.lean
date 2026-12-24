module

public import DCH.Hull.ChartSlotGroveTableKeys
public import DCH.Hull.ChartSlotGroveIndexTerminal
public import DCH.Hull.ChartSlotGroveIndexLayout
import Mathlib.Tactic

/-! Every old public occurrence other than the pivot remains in the edited root at the same address. Transport both occurrence and point addresses through the packed heap map. -/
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

open Prepare.Operand.Index (From same_cells from_old preserved terminal)

theorem retain_map {g : Names} (old : From H K node p)
    (chain : Thread K node X) (embedding : Embeds g ∅ K J)
    (held : ∀i∈H.keys,g i=i) : From H J node p := by
  intro A before B after y hy ne
  have out := Lift.renamed_thread embedding chain
  rw [held node (Merger.Physical.SharedHandle.Retained.read_live before.forward.1)] at out
  rw [←same_cells out after]
  have mem := old A before X chain y hy ne
  have address := held y.addr (before.cells.live _ (List.mem_map_of_mem hy))
  obtain ⟨_,rd,_⟩ := (Merger.Physical.SourceSplice.Chain.hasPayload before.cells hy).2
  have base := held y.base (Finmap.mem_of_lookup_eq_some rd)
  exact List.mem_map.mpr ⟨y,mem,by simp [Lift.moved,address,base]⟩

end Upward

namespace Prepare.Operand.Index
variable {work : ℕ} {xs : List (Finset Point)}

theorem Climbed.retain (path : Climbed hs ranks d p H node x S n T src dst xs work) :
    From H dst.heap node p := by
  induction path with
  | @done first cur =>
    obtain ⟨J,j,z,stack,_,kept⟩ := cur.up
    generalize first.reg 8=pointer at stack
    cases stack
    exact kept
  | more _ _ _ ih => exact ih

theorem Journey.retain (out : Journey hs ranks d p H node x S n s u J xs work) :
    From H J node p := by
  obtain ⟨t,L,K,e,ys,cost,step_,sent,_,_⟩ := out.path
  obtain ⟨dst,_,path,g,image,fixed⟩ := sent.trace
  obtain ⟨_,_,_,thread,_⟩ := path.output.2.rows
  exact Upward.retain_map path.retain thread image (fun _ h => fixed _ (step_.keys h))

end Prepare.Operand.Index

namespace Upward
open Prepare.Operand.Index (From same_cells)
variable {work : ℕ} {xs : List (Finset Point)}

theorem Shipment.retain (out : Shipment hs ranks d p H node x S n s u J xs work) :
    From H J node p := by
  obtain ⟨t,L,_,journey,more,_⟩ := out.stage
  obtain ⟨_,_,_,thread,_⟩ := journey.output.rows
  intro A before B after y hy ne
  rw [←same_cells (thread.extend more) after]
  exact journey.retain _ before _ thread _ hy ne

end Upward

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
