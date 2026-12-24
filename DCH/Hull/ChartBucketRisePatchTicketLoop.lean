module

public import DCH.Hull.ChartBucketRisePatchTicketAction
import Mathlib.Tactic

/-! The physical journal loop returns the exact symbolic batch state. Consecutive steps share the same frame, packet, and line locators. -/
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


set_option maxRecDepth 4096 in
theorem Pending.loop_runs
    (old : Pending a idx cs s own rest frame c f A q fb keep)
    (onSplit : Local) (flag : (driver onSplit).Guard s)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤j) (ok : Plan a c idx cs) :
    let G := driver onSplit
    let out := batch a idx cs
    ∃t next d g B work peak,
      G.loop.Runs s t work peak ∧
      Pending a out.ret.data [] t next rest frame d g B q fb keep ∧
      t.extra G.cursor=.nil ∧ Buckets.Continuation c d q q fb ∧
      work+d.potential g out.ret.data≤c.potential f idx+additional M a c idx cs+
        (rate N M+21)*out.time+1 := by
  let G := driver onSplit
  induction cs generalizing idx s own c f A with
  | nil =>
    have stop : s.extra G.cursor=.nil := old.registry.stop
    have no := flag.test
    simp only [show s.extra (driver onSplit).cursor=.nil from stop,ne_eq,not_true_eq_false,
      decide_false] at no
    refine ⟨s,own,c,f,A,1,s.size,Routine.while_done no,old,stop,Buckets.Continuation.id ..,?_⟩
    change 1+c.potential f idx≤_
    omega
  | cons cmd cs ih =>
    rw [Plan] at ok
    obtain ⟨i,row,t,next,d,g,B,work,peak,ptr,rd,kind,go,done,cont,paid⟩ :=
      old.action onSplit flag limit compareTime large ok.1
    have fetch := G.fetch_runs s ptr (by
      rw [old.heap,←Finmap.union_assoc];exact retain _ _ _ _ rd)
    have branch := G.dispatch_runs flag kind go
    obtain ⟨u,tail,mem,regs,active⟩ := G.flag_runs t
    have body_ := Routine.seq_runs (port 0) fetch (Routine.seq_runs (port 0) branch tail)
    obtain ⟨v,last,w,b,C',time,peak',loop_,fin,stop,rest_,cost⟩ :=
      ih (done.move mem regs) active (ok.2.resume cont)
    have yes := flag.test
    simp only [ptr,ne_eq,reduceCtorEq,not_false_eq_true,decide_true] at yes
    have full := Routine.while_step yes body_ loop_
    refine ⟨v,last,w,b,C',work+21+time,_,full.mono (by omega) le_rfl,fin,stop,cont.trans rest_,?_⟩
    rw [additional_eq cont] at cost
    change work+21+time+w.potential b (batch a (one a idx cmd).ret.data cs).ret.data≤
      c.potential f idx+additional M a c idx (cmd::cs)+(rate N M+21)*
        ((one a idx cmd).time+(batch a (one a idx cmd).ret.data cs).time)+1
    rw [additional,Nat.mul_add,Nat.add_mul]
    have positive := one_pos a idx cmd
    omega

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
