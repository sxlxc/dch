module

public import DCH.Hull.ChartSlotPeelShelterDrain
import Mathlib.Tactic

/-! The current heap and both subtrees survive the actual iterative stack execution, including all nested tombstone removals. -/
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

variable {reply : List ℕ} {cost alloc : ℕ}
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig

theorem On.execute (old : On G route cur) (ok : route.Valid live cur)
    (run : route.Execute live cur p last reply cost alloc) :
    On G route last ∧ route.Valid (JoinDelete.markBit live p) last := by
  obtain ⟨_,_,_,_,_,call,_,_,stack,_⟩ := run
  exact (old.call ok call).drain (next_valid ok call) stack

theorem Forest.execute (old : Forest hs ranks route cur l r node i A B)
    (ok : route.Valid live cur) (run : route.Execute live cur p last reply cost alloc) :
    Forest hs ranks route last l r node i A B ∧
    route.Valid (JoinDelete.markBit live p) last ∧
    Family hs ranks ∅ route.dir last.mem.heap l node A ∧
    Family hs ranks ∅ route.dir last.mem.heap r i B := by
  obtain ⟨a,b,G,left,right,protected_⟩ := old
  obtain ⟨end_,valid⟩ := protected_.execute ok run
  have forest : Forest hs ranks route last l r node i A B := ⟨a,b,G,left,right,end_⟩
  exact ⟨forest,valid,forest.current valid⟩

local notation "unit_" => (Site.rate (Port.revised Books.rate)+133)

theorem Controller.delete (old : Controller hs ranks route live cur l r node i A B)
    (here : p∈leafPoints cur.cells) (alive : live p=true) :
    let before := Site.remainingSet (route.store cur) live
    let after := JoinDelete.markBit live p
    let packet_ := JoinDelete.newlyVisible before (before.erase p)
    ∃last cost alloc,
      route.Execute live cur p last (packet_.map route.dir.base) cost alloc ∧
      Controller hs ranks route after last l r node i A B ∧
      Family hs ranks ∅ route.dir last.mem.heap l node A ∧
      Family hs ranks ∅ route.dir last.mem.heap r i B ∧
      Site.remainingSet (route.store last) after=before.erase p ∧
      (Site.remainingSet (route.store last) after).card+1=before.card ∧
      cost+route.balance unit_ after last≤route.balance unit_ live cur+
        (3*unit_+34)*(1+packet_.length) ∧
      last.room≤cur.room ∧ alloc≤(route.store cur).card := by
  obtain ⟨last,cost,alloc,go,valid,clean,marks,bounds⟩ :=
    route.delete old.valid old.clean old.localMarks here alive
  obtain ⟨forest,_,trees⟩ := old.forest.execute old.valid go
  exact ⟨last,cost,alloc,go,⟨valid,forest,clean,marks⟩,trees.1,trees.2,bounds⟩
end Shelter

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
