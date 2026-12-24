module

public import DCH.Hull.ChartSlotGrovePortalTurn
public import DCH.Hull.ChartSlotGroveTableSurvivors
import Mathlib.Tactic

/-! Paths from the last turn of the ascent survive register packing and report delivery. At height one they come directly from the singleton deletion. -/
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

open Prepare (LinkedAt linked_of_paths root_linked)
open Prepare.Operand.Index (same_cells)
variable {work : ℕ} {xs : List (Finset Point)}

theorem Prepare.LinkedAt.embed {g : Names} (links : LinkedAt H node)
    (thread : Thread H node X) (embed : Embeds g ∅ H J) (fixed : g node=node) :
    LinkedAt J node := by
  have th := Lift.renamed_thread embed thread
  have paths := Lift.renamed_paths embed (links X thread)
  rw [fixed] at th paths
  exact linked_of_paths th paths

theorem Prepare.LinkedAt.extend (links : LinkedAt H node)
    (thread : Thread H node X) (more : Extends H J) : LinkedAt J node :=
  linked_of_paths (thread.extend more) ((Above.extend more).paths (links X thread))

theorem Replaced.linked (strike_ : Replaced hs ranks d p H node x n s t L e S) :
    LinkedAt L e.scene.root := by
  obtain ⟨_,done_⟩ := strike_.run
  exact root_linked done_.head

namespace Prepare.Operand.Index

theorem Journey.terminalPaths (out : Journey hs ranks d p H node x S 0 s u J xs work) :
    LinkedAt J node := by
  obtain ⟨t,L,K,e,ys,cost,step_,sent,_,_⟩ := out.path
  obtain ⟨a,done_⟩ := step_.run
  have eq := (step_.trace.stack done_).empty.2.2.2.1
  have links := step_.linked
  rw [eq] at links
  obtain ⟨dst,_,path,g,image,fixed⟩ := sent.trace
  obtain ⟨_,_,_,thread,_⟩ := path.output.2.rows
  have same : dst.heap=L := by cases path;rfl
  rw [←same] at links
  exact links.embed thread image (fixed _ (by
    change node∈L.keys
    rw [←same]
    exact Merger.Physical.SharedHandle.Retained.read_live thread.forward.1))

end Prepare.Operand.Index

theorem Upward.Shipment.terminalPaths
    (out : Upward.Shipment hs ranks d p H node x S 0 s u J xs work) : LinkedAt J node := by
  obtain ⟨_,_,_,journey,ext,_⟩ := out.stage
  obtain ⟨_,_,_,thread,_⟩ := journey.output.rows
  exact journey.terminalPaths.extend thread ext

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
