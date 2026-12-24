module

public import DCH.Hull.ChartSlotPeelShelterCapacity
import Mathlib.Tactic

/-! Sequential invoice for opening an extractor and a subsequent arbitrary deletion at its stable base. -/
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

namespace Answer

open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig
variable {route : Site.Route} {cur : Site.Cursor} {charges bound_ room_ : ℕ}

local notation "tariff" => (Site.rate (Port.revised Books.rate)+133)

def ReadyFor (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (route : Site.Route) (cur : Site.Cursor) (l r : Block rep) (node i : ℕ)
    (A B : List Cell) (S T : Finset Point) (charges bound_ room_ : ℕ) :=
  ∀q∈T,let after := JoinDelete.markBit (fun _ => true) q; ∃last cost alloc,
      route.Execute (fun _ => true) cur q last ((packet S q).map route.dir.base) cost alloc ∧
      Shelter.Controller hs ranks route after last l r node i A B ∧
      Family hs ranks ∅ route.dir last.mem.heap l node A ∧
      Family hs ranks ∅ route.dir last.mem.heap r i B ∧
      Site.remainingSet (route.store last) after=S.erase q ∧
      (Site.remainingSet (route.store last) after).card+1=S.card ∧
      cur.work+cost+charges+route.balance tariff after last≤
        bound_+(3*tariff+34)*(1+(packet S q).length) ∧
      last.room≤room_ ∧ alloc≤S.card

private theorem charge {a b c d e f g : ℕ} (old : a+c+b≤d) (step : e+f≤b+g) :
    a+e+c+f≤d+g := by omega

theorem enabled (ok : Shelter.Controller hs ranks route (fun _ => true) cur l r node i A B)
    (ids : route.store cur=S) (leaf : leafPoints cur.cells=T)
    (cost : cur.work+charges+cur.reserve≤bound_) (fit : cur.room≤room_) :
    ReadyFor hs ranks route cur l r node i A B S T charges bound_ room_ := by
  intro q hq
  obtain ⟨last,cost_,alloc,step,next_,below,other,change,count,time,cap,size⟩ :=
    ok.delete (p:=q) (leaf.symm ▸ hq) rfl
  have prior : Site.remainingSet (route.store cur) (fun _ => true)=S := by
    simp [Site.remainingSet,ids]
  have reserve : route.balance tariff (fun _ => true) cur=cur.reserve := by
    rw [Site.Route.balance,Site.Route.backlog,prior,ids,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
  rw [prior] at step change count
  rw [show route.balance (Site.rate (Port.revised Books.rate)+133) (fun _ => true) cur=cur.reserve
    from reserve,prior] at time
  rw [ids] at size
  exact ⟨last,cost_,alloc,step,next_,below,other,change,count,
    charge cost time,cap.trans fit,size⟩

end Answer

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
