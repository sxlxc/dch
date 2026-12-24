module

public import DCH.Hull.ChartSlotPeelShelterCascade
public import DCH.JoinDelete.ExtractorRouteCascadeFinish
import Mathlib.Tactic

/-! Run the active extractor recursively with marked hidden points and restore both residual trees. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

open Prepare Prepare.Operand.Index
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SharedHandle.Creation (lookup_of_fields)
variable {G : Rows 9} {pool : Finset ℕ} {child leaf root : ℕ}
  {q : Wire.Mounted H J d S T A B i j child leaf root}

open JoinDelete.Physical.ExtractorGate.Paper.Refresh
open Merger.Physical.SourceSplice (Links nextAt build_chain chain_fields)
open PointerMachine.RecordFields
variable {a b c : ExtractorMove.Mem} {owner : ℕ}
open JoinDelete.Physical.ExtractorGate.Routed (Site)

open JoinLevel (allocated alloc alloc_runs)

open LocatorStack (Stack)
variable {bs : List Bill} {slots : Point → List ℕ}

open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open JoinDelete.Physical.ExtractorGate.Routed.Site (leafPoints added)
variable {prior : Point → List ℕ}

open Lift (moved renamed_read)
variable {g : Names}
open SingletonEdit (small)

open LocatorStack (BatchFrame region)
open JoinDelete.Physical.ExtractorGate.Routed (Site)
variable {first second : Site} {U : Finset Point}

open JoinDelete.Physical.ExtractorGate.Routed
variable {area : Rows 6} {last : ℕ → ℕ} {new_ : ExtractorMove.Mem}


open Upward (reports)
open JoinDelete.ReplyPath (remaining)
variable {ps : List Point}

open Arena (clearedRows clearedRows_lookup clearedRows_keys)
open Merger.Physical.SharedHandle (base_copy)
variable {front back : Site}

namespace Shelter
variable {route : Site.Route} {cur last mid : Site.Cursor} {live : Point → Bool}
  {pending acc result : List Point} {visits deaths generated : ℕ}

structure Controller (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (route : Site.Route) (live : Point → Bool) (cur : Site.Cursor)
    (l r : Block rep) (node i : ℕ) (A B : List Cell) : Prop where
  valid : route.Valid live cur
  forest : Forest hs ranks route cur l r node i A B
  clean : Site.CleanTop (route.store cur) live
  localMarks : route.localMarks live

theorem Controller.current (old : Controller hs ranks route live cur l r node i A B) :
    Family hs ranks ∅ route.dir cur.mem.heap l node A ∧
    Family hs ranks ∅ route.dir cur.mem.heap r i B :=
  old.forest.current old.valid

theorem Controller.finish (old : Controller hs ranks route live cur l r node i A B)
    (here : p∈leafPoints cur.cells) :
    let before := Site.remainingSet (route.store cur) live
    let after := JoinDelete.markBit live p
    ∃mid cells last visits deaths generated,
      route.call live cur p mid cells ∧
      JoinDelete.CleanRun (route.purgeStep after) after mid (cells.map Cell.point) []
        last (JoinDelete.newlyVisible before (before.erase p)).reverse visits deaths generated ∧
      Controller hs ranks route after last l r node i A B ∧
      Site.remainingSet (route.store last) after=before.erase p ∧
      Family hs ranks ∅ route.dir last.mem.heap l node A ∧
      Family hs ranks ∅ route.dir last.mem.heap r i B := by
  obtain ⟨mid,cells,last,visits,deaths,generated,go,trace_,valid,clean,set_⟩ :=
    route.finish old.valid old.clean old.localMarks here
  have forest := (old.forest.call old.valid go).clean trace_
  exact ⟨mid,cells,last,visits,deaths,generated,go,trace_,
    ⟨valid,forest,clean,old.localMarks.after old.valid here⟩,set_,forest.current valid⟩
end Shelter

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
