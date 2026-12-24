module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverFrame
import Mathlib.Tactic

/-! Keep the dictionary ports separate from both the wide editor and the recovery cursor. -/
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

open Merger.Physical.BridgeCode (Atom)

open Merger.Physical.BridgeCode (Script assign load)
open Parametric.Outer Kinetic.Tournament
open TicketTree.Flags (Status flags)
open Grove (original Postponed tombstones)
open JournalAdapter.InPlace.Expanded (W)
namespace Recover
variable {R T : Finset Point} {ps : List Point}
set_option maxRecDepth 6000
variable {u v z : Machine} {status : Point → Status} {w : Word}

def mount : Fin 24 ↪ Fin total := ⟨Fin.natAdd (depth+26),by
  intro i j eq
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))⟩

def dict (u : Machine) : TicketTree.Wide := RegisterMap.gather mount u
def scratch (i : Fin 26) : Fin total := Fin.castAdd 24 (Fin.natAdd depth i)
def cursor (u : Machine) := u.reg (scratch 0)
def Given (u : Machine) (p : Point) := u.reg 1=.scalar p.1 ∧ u.reg 2=.scalar p.2

def Stable (u v : Machine) : Prop :=
  ∀i : Fin (depth+26),v.reg (Fin.castAdd 24 i)=u.reg (Fin.castAdd 24 i)

theorem Stable.chart (keep : Stable u v) : (work v).extra=(work u).extra :=
  funext fun i => keep (ChartIndex.persistent 26 i)

theorem Stable.cursor (keep : Stable u v) : Recover.cursor v=Recover.cursor u :=
  keep (Fin.natAdd depth 0)

theorem Stable.given (keep : Stable u v) (arg : Given u p) : Given v p :=
  ⟨(keep 1).trans arg.1,(keep 2).trans arg.2⟩

theorem Stable.trans (a : Stable u v) (b : Stable v z) : Stable u z :=
  fun i => (b i).trans (a i)

theorem away (i : Fin 24) (y : Fin (depth+26)) : mount i≠Fin.castAdd 24 y := by
  intro eq
  have h := congrArg Fin.val eq
  simp only [mount,Function.Embedding.coeFn_mk,Fin.val_natAdd,Fin.val_castAdd] at h
  omega

def send : Script total 6 := .seq (assign (.copy 1 (mount 6))) (assign (.copy 2 (mount 13)))
def sent (u : Machine) : Machine := (u.put (mount 6) (u.reg 1)).put (mount 13) (u.reg 2)

set_option maxRecDepth 6000 in
theorem send_runs (u : Machine) (arg : Given u p) :
    (send.code 0).Runs u (sent u) 3 u.size ∧ Stable u (sent u) ∧
      TicketTree.Flags.Keeps (dict u) (dict (sent u)) ∧
      (dict (sent u)).reg 6=.scalar p.1 ∧ (dict (sent u)).reg 13=.scalar p.2 := by
  have ev : send.exec u=some (sent u) := rfl
  have other (i : Fin 24) (x : i≠6) (y : i≠13) :
      (dict (sent u)).reg i=(dict u).reg i := by
    change (sent u).reg (mount i)=u.reg (mount i)
    simp only [sent,Store.put,Function.update_of_ne (mount.injective.ne y),
      Function.update_of_ne (mount.injective.ne x)]
  have x : (dict (sent u)).reg 6=u.reg 1 := by
    change (sent u).reg (mount 6)=_
    simp only [sent,Store.put,Function.update_of_ne (mount.injective.ne (by decide : (6 : Fin 24)≠13)),
      Function.update_self]
  have y : (dict (sent u)).reg 13=u.reg 2 := Function.update_self ..
  refine ⟨(send.sound 0 ev).1.mono (by decide) le_rfl,?_,
    ⟨other _ (by decide) (by decide),other _ (by decide) (by decide),other _ (by decide) (by decide)⟩,
    x.trans arg.1,y.trans arg.2⟩
  intro i
  simp [sent,Store.put,Function.update_of_ne (away 13 i).symm,
    Function.update_of_ne (away 6 i).symm]

set_option maxRecDepth 6000 in
theorem mounted {prog : Routine 24 6} {out : TicketTree.Wide} {cost peak : ℕ}
    (go : prog.Runs (dict u) out cost peak) :
    ∃v,(RegisterMap.program prog mount).Runs u v cost peak ∧ Stable u v ∧ dict v=out := by
  have run := RegisterMap.runs prog mount u.reg go
  unfold dict at run
  rw [RegisterMap.store_gather] at run
  exact ⟨_,run,fun i => RegisterMap.outside mount u.reg out.reg (fun a => away a i),RegisterMap.gather_store ..⟩

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
