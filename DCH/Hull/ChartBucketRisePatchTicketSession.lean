module

public import DCH.Hull.ChartBucketRisePatchTicketTrace
import Mathlib.Tactic

/-! Expose both directional and point-contact queries between any two verified Mixed.Forest.Session.updates. The query executions preserve the complete marked editor and spend no edit credit. -/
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


open Slot.Primary.Grove (Archived original)
open Slot.Primary.Grove.Historical (Fresh)
variable {past target : Archived rep j}


open Slot.Primary.Grove.Cleanup (perPath)
open LowHistory (Request issued)
open Mixed.Forest (Execution)
open DeferredEdits (suspended)
variable {big : 256≤j} {R T : Finset Point} {xs : List Request} {del : Bool}


open Mixed.Forest.Session (Action ProgramCalls enter enter_arg writeWith)
variable {u : DeskState} {ops₀ : List Action}

theorem MarkedEditor.write
    (old : MarkedEditor hs j (inside u) frame past a fee)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (scope : DeferredEdits.Within a past R) (go : RequestStep big n a R (del,p) b T) :
    ∃v fresh price time,
      (writeWith command del).Runs (enter u p) v time (u.size+time) ∧
      MarkedEditor hs j (inside v) frame fresh b price ∧ DeferredEdits.Within b fresh T ∧
      time+cleanCredit N M n b price fresh≤
        cleanCredit N M n a fee past+cost hs N M j n del := by
  obtain ⟨t,fresh,price,time,run,next,small,paid⟩ :=
    old.command_runs limit compareTime scope go
  rw [←Mixed.Forest.Session.convert] at run
  obtain ⟨v,step,heap,regs⟩ := ChartIndex.edit_runs (command del) (enter u p) run
  exact ⟨v,fresh,price,time,step,next.change heap regs,small,paid⟩

private theorem telescope_calls {w t x y z l m : ℕ} (a : w+y≤x+l) (b : t+z≤y+m) :
    w+t+z≤x+(l+m) := by omega

def replay (big : 256≤j) (a : State hs baseHeap j) : List Request → State hs baseHeap j
  | [] => a
  | (false,p)::xs =>
    if ok : a.data.count+1≤2^(j+1) ∧ p∉a.data.live then
      replay big (a.add p big ok.1 ok.2).ret xs
    else a
  | (true,p)::xs =>
    if live : p∈a.data.live then replay big (a.erase p big live).ret xs else a

theorem RequestStep.replay_eq (step : RequestStep big n a R (del,p) b T)
    (xs : List Request) : replay big a ((del,p)::xs)=replay big b xs := by
  cases step with
  | add p room fresh => rw [replay,dite_eq_left (And.intro room fresh)]
  | erase p live => rw [replay,dite_eq_left live]

set_option maxRecDepth 4096 in
theorem MarkedEditor.session_exact
    (old : MarkedEditor hs j (inside u) frame past a fee)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (scope : DeferredEdits.Within a past R) (ok : Enabled big n a R (Mixed.Forest.Session.updates ops₀)) :
    ∃v w,∃b : State hs baseHeap j,∃fresh price T,
      ProgramCalls command j (u.size+w+pathTime j) a.data.live u v w ops₀ ∧
      MarkedEditor hs j (inside v) frame fresh b price ∧
      b=replay big a (Mixed.Forest.Session.updates ops₀) ∧
      DeferredEdits.Within b fresh T ∧
      b.data.live=LowHistory.result a.data.live (Mixed.Forest.Session.updates ops₀) ∧
      b.data.count=LowHistory.issued a.data.count (Mixed.Forest.Session.updates ops₀) ∧
      w+cleanCredit N M n b price fresh≤
        cleanCredit N M n a fee past+total hs N M j n (Mixed.Forest.Session.updates ops₀) := by
  induction ops₀ generalizing u a R past fee with
  | nil =>
    exact ⟨u,0,a,_,_,R,.done (Nat.le_add_right ..),old,rfl,scope,rfl,rfl,by simp [Mixed.Forest.Session.updates,total]⟩
  | cons cmd cmds ih =>
    cases cmd with
    | update del p =>
      rw [Mixed.Forest.Session.updates] at ok
      cases ok with
      | step step tail =>
        obtain ⟨v,new_,price,m,run,next,safe,paid⟩ := old.write limit compareTime scope step
        obtain ⟨y,w,out,fresh,price',T,seq,done,eq,resume,live,count,bill⟩ := ih next safe tail
        rw [step.effect.1] at live seq
        rw [step.effect.2] at count
        refine ⟨y,m+w,out,fresh,price',T,.update (run.mono le_rfl ?_) (seq.enlarge ?_),
          done,by rw [Mixed.Forest.Session.updates,step.replay_eq,eq],resume,live,count,telescope_calls paid bill⟩
        · omega
        · have bound := run.output_size
          omega
    | vertical q =>
      let y := enter u (q.num,q.den)
      have ready := old.change (t:=inside y) rfl (Mixed.Forest.Session.kept ..)
      obtain ⟨v,ans,run,heap,regs,out,correct⟩ := ready.readable.read_max (u:=y) big q (enter_arg ..)
      obtain ⟨t,w,b,fresh,price,T,seq,done,eq,resume,live,count,bill⟩ := ih (ready.change (t:=inside v) heap regs) scope ok
      have size : v.size=u.size := congrArg (fun h : Rows 6 => h.keys.card) heap
      rw [size] at seq
      exact ⟨t,w,b,fresh,price,T,.vertical q
        (run.mono le_rfl (Nat.add_le_add_right (Nat.le_add_right ..) _)) heap out correct seq,
        done,eq,resume,live,count,bill⟩
    | contact p =>
      let y := enter u p
      have ready := old.change (t:=inside y) rfl (Mixed.Forest.Session.kept ..)
      obtain ⟨v,ans,run,heap,regs,out,correct⟩ := ready.readable.read_contact (u:=y) big p (enter_arg ..)
      obtain ⟨t,w,b,fresh,price,T,seq,done,eq,resume,live,count,bill⟩ := ih (ready.change (t:=inside v) heap regs) scope ok
      have size : v.size=u.size := congrArg (fun h : Rows 6 => h.keys.card) heap
      rw [size] at seq
      exact ⟨t,w,b,fresh,price,T,.contact p
        (run.mono le_rfl ((Nat.le_add_right u.size w).trans (Nat.le_add_right ..))) heap out correct seq,
        done,eq,resume,live,count,bill⟩

set_option maxRecDepth 4096 in
theorem MarkedEditor.session
    (old : MarkedEditor hs j (inside u) frame past a fee)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (scope : DeferredEdits.Within a past R) (ok : Enabled big n a R (Mixed.Forest.Session.updates ops₀)) :
    ∃v w,∃b : State hs baseHeap j,∃fresh price,
      ProgramCalls command j (u.size+w+pathTime j) a.data.live u v w ops₀ ∧
      MarkedEditor hs j (inside v) frame fresh b price ∧
      b.data.live=LowHistory.result a.data.live (Mixed.Forest.Session.updates ops₀) ∧
      b.data.count=LowHistory.issued a.data.count (Mixed.Forest.Session.updates ops₀) ∧
      w+cleanCredit N M n b price fresh≤
        cleanCredit N M n a fee past+total hs N M j n (Mixed.Forest.Session.updates ops₀) := by
  obtain ⟨v,w,b,fresh,price,T,seq,done,_,_,live,count,bill⟩ :=
    old.session_exact limit compareTime scope ok
  exact ⟨v,w,b,fresh,price,seq,done,live,count,bill⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
