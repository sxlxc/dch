module

public import DCH.Hull.ChartSlotPeelShelterReusable
public import DCH.JoinDelete.ExtractorRouteCascadeHistory
import Mathlib.Tactic

/-! Recover both child families from every accepted stack history, including marked and recursive dispatches. -/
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

variable {packets : List (List ℕ)} {addresses : List ℕ} {ps_ : List Point}
local notation "unit_" => (Site.rate (Port.revised Books.rate)+133)

theorem Forest.session (old : Forest hs ranks route cur l r node i A B)
    (ok : route.Valid live cur) (run : Site.Session route cur live addresses last packets cost alloc) :
    Forest hs ranks route last l r node i A B := by
  induction run with
  | nil => exact old
  | cons step _ ih =>
    obtain ⟨forest,valid,_⟩ := old.execute ok step
    exact ih forest valid

theorem Controller.history (old : Controller hs ranks route live cur l r node i A B)
    (legal : Site.Eligible live cur ps_) :
    let before := Site.remainingSet (route.store cur) live
    let after := Site.switchedOff live ps_
    let answer := Site.answers before ps_
    ∃last cost peak,
      Site.Session route cur live (ps_.map route.dir.base) last (Site.encoded route answer) cost peak ∧
      Controller hs ranks route after last l r node i A B ∧
      Family hs ranks ∅ route.dir last.mem.heap l node A ∧
      Family hs ranks ∅ route.dir last.mem.heap r i B ∧
      Site.remainingSet (route.store last) after=before \ ps_.toFinset ∧
      cost+route.balance unit_ after last≤
        route.balance unit_ live cur+(3*unit_+34)*(ps_.length+Site.outputSize answer) ∧
      cost+route.balance unit_ after last≤
        route.balance unit_ live cur+(3*unit_+34)*(ps_.length+(Site.obscured before).card) ∧
      peak≤cur.room+route.domain.card := by
  obtain ⟨last,cost,peak,go,settled,bounds⟩ :=
    route.history ⟨old.valid,old.clean,old.localMarks⟩ legal
  have forest := old.forest.session old.valid go
  have fresh : Controller hs ranks route (Site.switchedOff live ps_) last l r node i A B :=
    ⟨settled.1,forest,settled.2.1,settled.2.2⟩
  exact ⟨last,cost,peak,go,fresh,fresh.current.1,fresh.current.2,bounds⟩
end Shelter

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
