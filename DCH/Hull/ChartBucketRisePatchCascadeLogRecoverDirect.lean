module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverReverse
import Mathlib.Tactic

/-! Insertion into the marked hierarchy with the dictionary and the remaining log stack banked out. The point need only be absent from the actual pending set. -/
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


open Slot.Primary
open Grove (Archived ArchivedForest)
open Grove.Cleanup (time space Bill)
variable {past : Archived rep j} {big : 256≤j} {live : p∈a.data.live}


local notation "WideStore" => JournalAdapter.InPlace.Expanded.Wide
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
local notation "mapped" => JournalAdapter.InPlace.Expanded.regs 105
variable {wide : WideStore 105} {tag : Word}
open Grove.Cleanup (Log perPath)

open Merger.Physical.BridgeCode (Atom)

open Merger.Physical.BridgeCode (Script assign load)
open Parametric.Outer Kinetic.Tournament
open TicketTree.Flags (Status flags)
open Grove (original Postponed tombstones)
open JournalAdapter.InPlace.Expanded (W)
namespace Recover
variable {R T : Finset Point} {ps : List Point}
set_option maxRecDepth 6000
variable {u v z : Machine} {status : Point → Status}

structure Clocks where
  key : ℕ
  nav : ℕ
  limit : PageKeyMachine.clock=key
  comparison : NavigationCompare.clock=nav

def measured : Clocks := ⟨_,_,rfl,rfl⟩

def Clocks.funds (rates : Clocks) (a : State hs baseHeap j) (fee : ℕ) (past : Archived rep j) :=
  cascadeCredit rates.key rates.nav (j^4) a fee past

def Clocks.insertBudget (rates : Clocks) (hs : Merger.Spec ops rep φ C) :=
  priceMultiple rates.nav*insertRate hs (cascadeRate rates.key rates.nav) rates.nav+18

def deposit (rates : Clocks) (hs : Merger.Spec ops rep φ C) (j : ℕ) :=
  rates.insertBudget hs*(j+1)

def actual : Code := windowInsert.bank 50

def carried (u : Machine) : Fin 50 → Word := Store.extra (R:=depth) (K:=50) u

theorem gathered {L : ℕ} (u : Memory (L+26+24) 6) :
    RegisterMap.gather (ChartIndex.editLayout L 26) (u.base (K:=24)) =
      u.base (R:=9+L) (K:=50) := by
  unfold RegisterMap.gather Store.base
  congr 1

theorem as_base (u : Machine) : work u=u.base (R:=depth) (K:=50) := gathered u

theorem packed (u : Machine) : (work u).extend (carried u)=u := by
  rw [as_base];exact Store.extend_base (R:=depth) (K:=50) u

theorem recovered (t : WideStore 105) (u : Machine) : work (t.extend (carried u))=t := by
  rw [as_base];exact Store.base_extend t (carried u)

theorem upper (t : WideStore 105) (u : Machine) (i : Fin 50) :
    (t.extend (carried u)).reg (Fin.natAdd depth i)=u.reg (Fin.natAdd depth i) := by
  simp [Store.extend,carried,Store.extra]

theorem carry_cursor (t : WideStore 105) (u : Machine) : cursor (t.extend (carried u))=cursor u :=
  upper t u 0

theorem carry_table (t : WideStore 105) (u : Machine) :
    TicketTree.Flags.Keeps (dict u) (dict (t.extend (carried u))) :=
  ⟨upper t u 26,upper t u 42,upper t u 43⟩



theorem chart_arg (arg : Given u p) : Argument (narrow (work u)) p := by
  change (narrow (work u)).reg (port 1)=_ ∧ (narrow (work u)).reg (port 2)=_
  simp only [JournalAdapter.InPlace.Expanded.public_port]
  exact ⟨arg.1,arg.2⟩

theorem Indexed.actual (rates : Clocks) (big : 256≤j)
    (old : Indexed u frame past a fee status n)
    (arg : Given u p) (fresh : p∉a.data.live) (room : a.data.count+1≤2^(j+1))
    (absent : p∉pendingPoints a past) :
    let b := (a.add p big room fresh).ret
    ∃v w q future,Recover.actual.Runs u v w (u.size+w) ∧
      (∀i : Fin 50,v.reg (Fin.natAdd depth i)=u.reg (Fin.natAdd depth i)) ∧
      Indexed v frame future b q status n ∧ pendingPoints b future=pendingPoints a past ∧
      w+rates.funds b q future≤rates.funds a fee past+deposit rates hs j := by
  obtain ⟨h,dis,chart,ok⟩ := old
  change TicketTree.Flags.State h (dict u) status n at ok
  obtain ⟨t,_,future,q,w,run,_,_,next,_,eq,paid⟩ :=
    chart.window_insert rates.limit rates.comparison (j^4) p big room fresh (chart_arg arg) absent
  have go := windowInsert.bank_runs (carried u) run
  rw [packed] at go
  refine ⟨_,w,q,future,go,upper t u,⟨h,dis,?_,ok.transfer (carry_table t u)⟩,eq,paid⟩
  rw [recovered];exact next

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
