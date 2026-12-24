module

public import DCH.Hull.ChartBucketRisePatchCascadeCreditCommand
import Mathlib.Tactic

/-! Updates at arbitrary directory depth interleaved with vertical and contact queries. Only updates spend the split reserve. -/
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

variable {b : State hs baseHeap j} {src_ after oldFrame : Rows 6}
  {more : BlockImage j → Prop}

open Slot.Primary
open Grove (Archived ArchivedForest original)
open Grove.Historical (Fresh)
open Grove.Cleanup (perPath time space Bill)
variable {past target : Archived rep j} {big : 256≤j} {live : p∈a.data.live}
local notation "mapped" => JournalAdapter.InPlace.Expanded.regs 105
local notation "lift_runs" => JournalAdapter.InPlace.Expanded.bank_runs


open LowHistory (Request issued)
open DeferredEdits (suspended)
variable {R T : Finset Point} {xs : List Request} {del : Bool}
open Mixed.Forest.Session (Action)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
local notation "edits" => Mixed.Forest.Session.updates
variable {ops₀ : List Action}
local notation "slots_" => JournalAdapter.InPlace.Expanded.W 105

open Parametric.Outer Kinetic.Tournament
open VerticalFold (SmallReply smallPort)
namespace SplitSession

variable {u v : Desk} {S : Finset Point} {w peak : ℕ}

/-- Every answer is read out before the next operation changes the public
ports. The work parameter bills edits only. The other two constructors
give the worst-case cost of each query, with no access to edit credit. -/
inductive CascadeCalls (j : ℕ) (peak : ℕ) :
    Finset Point → Desk → Desk → ℕ → List Action → Prop where
  | done {S : Finset Point} {u : Desk} (small : u.size≤peak) : CascadeCalls j peak S u u 0 []
  | update {S : Finset Point} {u v y : Desk} {d : Bool} {p : Point} {m n : ℕ} {xs : List Action}
      (run : (cascadeWrite d).Runs (enter u p) v m peak)
      (tail : CascadeCalls j peak ((editOp d p).apply S) v y n xs) :
      CascadeCalls j peak S u y (m+n) (.update d p::xs)
  | vertical {S : Finset Point} {u v y : Desk} {ans : Option Point} {n : ℕ} {xs : List Action} (q : Ratio)
      (run : maxRead.Runs (enter u (q.num,q.den)) v (readTime j) peak)
      (heap : v.heap=u.heap) (reply : PointReply v ans)
      (correct : DirectionalAnswer S q.value ans)
      (tail : CascadeCalls j peak S v y n xs) :
      CascadeCalls j peak S u y n (.vertical q::xs)
  | contact {S : Finset Point} {u v y : Desk} {ans : Option Point} {n : ℕ} {xs : List Action} (p : Point)
      (run : touchRead.Runs (enter u p) v (touchTime j) peak)
      (heap : v.heap=u.heap) (reply : PointReply v ans)
      (correct : ContactResult S p ans)
      (tail : CascadeCalls j peak S v y n xs) :
      CascadeCalls j peak S u y n (.contact p::xs)

theorem CascadeCalls.enlarge (seq : CascadeCalls j peak S u v w ops₀) (more : peak≤cap) :
    CascadeCalls j cap S u v w ops₀ := by
  induction seq with
  | done small => exact .done (small.trans more)
  | update run _ ih => exact .update (run.mono le_rfl more) ih
  | vertical q run heap reply correct _ ih =>
    exact .vertical q (run.mono le_rfl more) heap reply correct ih
  | contact p run heap reply correct _ ih =>
    exact .contact p (run.mono le_rfl more) heap reply correct ih


private theorem telescope_calls {w t x y z l m : ℕ} (a : w+y≤x+l) (b : t+z≤y+m) :
    w+t+z≤x+(l+m) := by omega

set_option maxRecDepth 4096 in
theorem cascade_exact
    (old : MarkedEditor hs j (core u) frame past a fee)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (scope : DeferredEdits.Within a past R) (ok : CascadeEnabled big n a R (Mixed.Forest.Session.updates ops₀)) :
    ∃v w,∃b : State hs baseHeap j,∃fresh price T,
      CascadeCalls j (u.size+w+pathTime j) a.data.live u v w ops₀ ∧
      MarkedEditor hs j (core v) frame fresh b price ∧
      b=replay big a (Mixed.Forest.Session.updates ops₀) ∧
      DeferredEdits.Within b fresh T ∧
      b.data.live=LowHistory.result a.data.live (Mixed.Forest.Session.updates ops₀) ∧
      b.data.count=LowHistory.issued a.data.count (Mixed.Forest.Session.updates ops₀) ∧
      w+cascadeCredit N M n b price fresh≤
        cascadeCredit N M n a fee past+cascadeTotal hs N M j n (Mixed.Forest.Session.updates ops₀) := by
  induction ops₀ generalizing u a R past fee with
  | nil =>
    exact ⟨u,0,a,_,_,R,.done (Nat.le_add_right ..),old,rfl,scope,rfl,rfl,by simp [Mixed.Forest.Session.updates,cascadeTotal]⟩
  | cons cmd cmds ih =>
    cases cmd with
    | update del p =>
      rw [Mixed.Forest.Session.updates] at ok
      cases ok with
      | step step tail =>
        obtain ⟨v,new_,price,m,run,next,safe,paid⟩ := cascade_write_run old limit compareTime scope step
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
      have ready := change (v:=y) old rfl (kept ..)
      obtain ⟨v,ans,run,heap,regs,out,correct⟩ := read_max (u:=y) (usable ready) big q (enter_arg ..)
      obtain ⟨t,w,b,fresh,price,T,seq,done,eq,resume,live,count,bill⟩ := ih (change (v:=v) ready heap regs) scope ok
      have size : v.size=u.size := congrArg (fun h : Rows 6 => h.keys.card) heap
      rw [size] at seq
      exact ⟨t,w,b,fresh,price,T,.vertical q
        (run.mono le_rfl (Nat.add_le_add_right (Nat.le_add_right ..) _)) heap out correct seq,
        done,eq,resume,live,count,bill⟩
    | contact p =>
      let y := enter u p
      have ready := change (v:=y) old rfl (kept ..)
      obtain ⟨v,ans,run,heap,regs,out,correct⟩ := read_contact (u:=y) (usable ready) big p (enter_arg ..)
      obtain ⟨t,w,b,fresh,price,T,seq,done,eq,resume,live,count,bill⟩ := ih (change (v:=v) ready heap regs) scope ok
      have size : v.size=u.size := congrArg (fun h : Rows 6 => h.keys.card) heap
      rw [size] at seq
      exact ⟨t,w,b,fresh,price,T,.contact p
        (run.mono le_rfl ((Nat.le_add_right u.size w).trans (Nat.le_add_right ..))) heap out correct seq,
        done,eq,resume,live,count,bill⟩



end SplitSession


end Mutable
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
