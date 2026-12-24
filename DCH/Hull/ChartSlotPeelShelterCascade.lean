module

public import DCH.Hull.ChartSlotPeelShelterDispatch
public import DCH.JoinDelete.ExtractorRouteCascadeBill
import Mathlib.Tactic

/-! The reserved heap survives a complete primary dispatch and every nested removal of an exposed tombstone. -/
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

def On (G : Rows 9) (g : Site.Route) (s : Site.Cursor) :=
  Shelter G s.client s.lower g.leaf s.cells s.slots

theorem On.call (old : On G route cur) (valid : route.Valid live cur)
    (run : route.call live cur p last Y) : On G route last := by
  obtain ⟨pre,pivot,post,_,_,eq,rfl,dispatch_,_⟩ := run
  have before := valid.1
  unfold On at old
  rw [eq] at old before
  exact old.dispatch before dispatch_

theorem On.clean (old : On G route cur)
    (run : JoinDelete.CleanRun (route.purgeStep live) live cur pending acc last result
      visits deaths generated) : On G route last := by
  induction run with
  | nil => exact old
  | keep _ _ ih => exact ih old
  | drop _ step _ _ ih₁ ih₂ =>
    obtain ⟨ok,_,_,act,_⟩ := step
    exact ih₂ (ih₁ (old.call ok act))

structure Forest (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (route : Site.Route) (cur : Site.Cursor) (l r : Block rep) (node i : ℕ)
    (A B : List Cell) : Prop where
  left : l.lines=route.right
  right : r.lines=route.other
  archive : ∃G,Family hs ranks ∅ route.dir G l node A ∧
    Family hs ranks ∅ route.dir G r i B ∧ On G route cur

theorem Forest.current (old : Forest hs ranks route cur l r node i A B) (valid : route.Valid live cur) :
    Family hs ranks ∅ route.dir cur.mem.heap l node A ∧
    Family hs ranks ∅ route.dir cur.mem.heap r i B
    := by
  obtain ⟨_,_,G,left,right,protected_⟩ := old
  rw [valid.2]
  unfold On at protected_
  exact ⟨protected_.keeps.tree left,protected_.keeps.tree right⟩

theorem Forest.call (old : Forest hs ranks route cur l r node i A B)
    (valid : route.Valid live cur) (run : route.call live cur p last Y) :
    Forest hs ranks route last l r node i A B := by
  obtain ⟨a,b,G,left,right,protected_⟩ := old
  exact ⟨a,b,G,left,right,protected_.call valid run⟩

theorem Forest.clean (old : Forest hs ranks route cur l r node i A B)
    (run : JoinDelete.CleanRun (route.purgeStep live) live cur pending acc last result
      visits deaths generated) : Forest hs ranks route last l r node i A B := by
  obtain ⟨a,b,G,left,right,protected_⟩ := old
  exact ⟨a,b,G,left,right,protected_.clean run⟩
end Shelter

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
