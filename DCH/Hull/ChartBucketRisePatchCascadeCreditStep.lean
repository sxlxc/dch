module

public import DCH.Hull.ChartBucketRisePatchTicketSplitCost
public import DCH.Hull.ChartBucketRisePatchCascadeOpenCommand
public import DCH.Hull.ChartBucketRisePatchCascadeCreditInvoice
import Mathlib.Tactic

/-! Dispatch a physical publication on a nonempty endpoint tree of any height. -/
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


local notation "WideStore" => JournalAdapter.InPlace.Expanded.Wide
open Perturb Filter
local notation "PP" => Buckets.Seek.Up.Flat.Rise.Adapter.Probe.Published
local notation "ProbeClock" => Buckets.Seek.Up.Flat.Rise.clock
local notation "ProbePast" => Buckets.Seek.Up.Flat.Rise.past
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
variable {wide next_ : WideStore 105}

open JournalAdapter.InPlace.Expanded (callerLane loaded public_port port_unchanged degree_unchanged caller)
local notation "newRate" => JournalAdapter.InPlace.Expanded.multiplier

open Rise.Adapter.FullEdit (accountIndex)
def cascadeDriver := JournalAdapter.InPlace.Expanded.General.driver cursor removeWide

set_option maxRecDepth 4096 in
theorem cascade_loaded (wide : WideStore 105) (i : ℕ) (r : Driver.Row) :
    narrow (cascadeDriver.loaded wide i r)=narrowDriver.loaded (narrow wide) i r :=
  by
    have eq : cascadeDriver.cursor=splitDriver.cursor := rfl
    have same : cascadeDriver.loaded wide i r=splitDriver.loaded wide i r := by
      unfold Driver.loaded
      rw [eq]
    exact (congrArg narrow same).trans (loaded_narrow wide i r)

theorem cascade_cursor (wide : WideStore 105) :
    (narrow wide).extra (bank.saved 19)=wide.extra cascadeDriver.cursor := caller wide cursor

set_option maxRecDepth 4096 in
theorem Pending.cascade_step
    (old : Pending a idx (.publish ids rs::cs) (narrow wide) own rest frame c f A q fb keep)
    (flag : cascadeDriver.Guard wide)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤j) (legal : Buckets.Stream.Legal c idx ids a.book.tag rs)
    (live : idx.tree.root≠.empty) :
    let G := cascadeDriver
    let cmd := Sentinels.Symbolic.Call.publish ids rs
    let out := one a idx cmd
    ∃i row t post g e n next,
      let d := atExtra post e
      wide.extra G.cursor=.ptr i ∧ (own ∪ rest).lookup i=some row ∧ row 1=.nil ∧
      (G.callee cmd).Runs (G.loaded wide i row) t (n+5) (wide.size+(n+5)) ∧
      (Routine.seq (port 0) (G.fetch.code (port 0)) G.dispatch).Runs wide t (n+5+14) (wide.size+(n+5)) ∧
      Pending a out.ret.data cs (narrow t) next rest frame d g (snapshot d g next fb) q fb keep ∧
      Movement c d f g (own ∪ rest) (next ∪ rest) own next q ∧
      Layer mutableBase j out.ret.data a.book.tag (Arena.project next) post.root ∧
      ∀ᶠ η in PositiveLimit,∀p : Buckets.Stream.Plan c idx η ids a.book.tag rs,
        Buckets.Split.Separated p.old →
        n+5+d.potential g out.ret.data+ProbeClock M c p.past≤
          c.potential f idx+allowance M post idx ids a.book.tag rs+newRate (accountIndex N) M*out.time+
          ProbeClock M c (ProbePast p (Sentinels.Symbolic.endpoints rs)) := by
  obtain ⟨i,r,ptr,rd,args,tail⟩ := old.commands
  have read : (own ∪ rest).lookup i=some r := old.source _ _ rd
  have moved := (old.registry.shift (G:=narrowDriver) rfl ptr read).1
  have actual : wide.heap.lookup i=some r := by
    change (narrow wide).heap.lookup i=_
    rw [old.heap];exact retain _ _ _ _ (old.read _ _ rd)
  obtain ⟨tags,decode,level⟩ := old.registry.naming
  have input : Buckets.Stream.Input c q fb a.book.tag (r 3) rs := by rw [←tags];exact args.2.2
  have root_ := old.root
  have degree_ := old.degree_
  have editor := old.endpoint live
  rw [cascade_cursor] at ptr
  rw [port_unchanged] at editor root_
  rw [degree_unchanged] at degree_
  obtain ⟨t,post,g,e,n,call,start,saved,_,cur,deg,_,done,_,layer,paid⟩ :=
    JournalAdapter.InPlace.Expanded.General.command_runs limit compareTime a decode tags level cursor removeWide
      wide flag editor large root_ ptr actual args.1 legal args.2.1 input degree_
  have nextQ : ReadyQueue c q fb ((narrow t).extra (bank.saved 19)) cs := by
    change t.extra cascadeDriver.cursor=r 0 at cur
    rw [cascade_cursor,cur];exact tail
  have regs := saved.projected
  change Preserved (narrow (cascadeDriver.loaded wide i r)) (narrow t) at regs
  rw [cascade_loaded] at regs
  have degrees : (narrow t).extra (degreeLane 105)=(narrow wide).extra (degreeLane 105) := by
    rw [degree_unchanged,degree_unchanged];exact deg
  rw [←JournalAdapter.InPlace.Expanded.local_eq t,←JournalAdapter.InPlace.Expanded.launch_eq] at done
  change PP (accountIndex N) M c post idx q (rest ∪ frame) fb ids a.book.tag rs f g e
    (localStore (launch (narrow (cascadeDriver.loaded wide i r)))) (localStore (narrow t)) n at done
  rw [cascade_loaded] at done
  obtain ⟨next,remain,_,update⟩ := advance_split old moved nextQ regs degrees rfl done
  have eq := masked_frame remain.heap remain.dis
  exact ⟨i,r,t,post,g,e,n,next,ptr,read,args.1,call,start,remain,update,
    by rw [←eq];exact layer,paid⟩


end Mutable
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
