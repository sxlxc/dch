module

public import DCH.Hull.ChartBucketRisePatchCascadeLogVisible
import Mathlib.Tactic

/-! The tester borrows the journal cursor register. Reset it before handing the unchanged chart to the selected update. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}


variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)

open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
variable {src dst : Buckets.Renew.Mem} {out : Buckets.Epoch}
  {e : Buckets.Batch.Extras} {M n fee : ℕ}
  {post : Config} {rep₀ : Sentinels.Symbolic.Report}

open Buckets.Renew.JournalAdapter (launch routed invoke invoke_runs)
open Buckets.Seek.Up.Flat.Feed (bootstrap work growth reserved)
local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock
variable {i : ℕ} {r : Driver.Row}

open Buckets.Seek.Up (Parent Layout)
variable {z : Parent} {tab : Layout} {cap : ℕ}

variable {B : ArchiveRows} {own rest : Rows 6}
open Buckets.First (retain recover extract)


namespace Mutable
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor (Endpoint)
open Buckets.Renew.JournalAdapter.InPlace (degreeLane)
open Buckets.Renew.JournalAdapter.InPlace.Unified (Available Accepts command_runs)
variable {keep : BlockImage j → Prop} {N : ℕ}
local notation "IP" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.Published
local notation "amount" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.amount
local notation "capacity" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.capacity

variable {b : State hs baseHeap j} {src_ after oldFrame : Rows 6}
  {more : BlockImage j → Prop}


open Slot.Primary
open Grove (Archived ArchivedForest)
open Grove.Cleanup (time space Bill)
variable {past : Archived rep j} {big : 256≤j} {live : p∈a.data.live}


local notation "WideStore" => JournalAdapter.InPlace.Expanded.Wide
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
local notation "mapped" => JournalAdapter.InPlace.Expanded.regs 105
variable {wide : WideStore 105} {tag : Word}
open Grove.Cleanup (Log perPath)

def cleared (s : Work 105) := s.put (slot (bank.saved 19)) .nil

theorem cleared_keep (s : Work 105) (i) (ne : i≠bank.saved 19) :
    (cleared s).extra i=s.extra i :=
  Function.update_of_ne (by simpa [slot] using ne) _ _

theorem cleared_check (s : Work 105) (i : Fin 39) (ne : i≠19) :
    bank.check (cleared s) i=bank.check s i :=
  cleared_keep s _ (fun h => ne (bank.saved.injective h))

theorem cleared_housed (old : bank.Housed a ⟨s.extra,h⟩ c f A keep) :
    bank.Housed a ⟨(cleared s).extra,h⟩ c f A keep := by
  obtain ⟨scope,v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,ok,guard_,fleet,marks⟩ := old
  have tree (i : Fin 24) := cleared_keep s _ (bank.outside 19 i)
  have held : Retained (bank.view ⟨s.extra,h⟩) (bank.view ⟨(cleared s).extra,h⟩) := by
    refine ⟨?_,cleared_check s 35 (by decide),cleared_check s 36 (by decide),
      cleared_check s 37 (by decide)⟩
    funext i
    fin_cases i
    · exact cleared_check s 5 (by decide)
    · exact cleared_check s 10 (by decide)
    · exact cleared_check s 12 (by decide)
    · exact cleared_check s 13 (by decide)
    · exact cleared_check s 14 (by decide)
    · exact cleared_check s 25 (by decide)
  have steady : Epoch.Registry.Uptake h h v.live v.live td td :=
    ⟨fun _ _ hx hy => ⟨rfl,hx,hy⟩,fun _ hit => ⟨hit,rfl,fun row rd => ⟨row,rd,rfl⟩⟩⟩
  have moved := ok.move held (frame:=∅) (by simp [Bank.view,RegisterMap.gather]) steady
  have header := entry.mounted
  refine ⟨scope,v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,
    ⟨⟨?_,?_,header.roster,header.release,header.unique,header.cover,
      (cleared_keep s _ (bank.points 19).symm).trans header.first,
      (cleared_keep s _ (bank.release 19).symm).trans header.chain⟩,entry.indexed,
      entry.book.transfer entry.indexed.index (tree 0) (tree 16) (tree 17)⟩,moved,guard_,fleet,marks⟩
  · change Header.Level ((cleared s).extra wires.header.level) _
    rw [cleared_keep _ _ (by rw [←bank.level];exact fun h => (by decide : (5 : Fin 39)≠19) (bank.saved.injective h))]
    exact header.level
  · change Header.Count ((cleared s).extra wires.header.live) _
    rw [cleared_keep _ _ (bank.count 19).symm]
    exact header.count

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
