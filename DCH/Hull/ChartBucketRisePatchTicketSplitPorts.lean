module

public import DCH.Hull.ChartBucketRisePatchTicketSplitInput
import Mathlib.Tactic

/-! Use the same query costs and layout on the widened machine. The private chart lanes are preserved. -/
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
open Buckets.Seek.Up.Flat.Rise.Adapter.Probe (accepts)
local notation "PP" => Buckets.Seek.Up.Flat.Rise.Adapter.Probe.Published
local notation "ProbeClock" => Buckets.Seek.Up.Flat.Rise.clock
local notation "ProbePast" => Buckets.Seek.Up.Flat.Rise.past
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
variable {wide next_ : WideStore 105}

open JournalAdapter.InPlace.Expanded (callerLane loaded public_port port_unchanged degree_unchanged caller)
local notation "newRate" => JournalAdapter.InPlace.Expanded.multiplier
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


abbrev Desk := Memory ((width+slots_)+26) 6
def work (u : Desk) : WideStore 105 := RegisterMap.gather (editLayout (width+slots_) 26) u
def core (u : Desk) := narrow (work u)
def maxRead := ChartIndex.linked (operand slots_ 1) (d:=25) (L:=26) (by decide) SecondaryEpoch.vertical6
def touchRead := ChartIndex.linked (operand slots_ 1) (d:=26) (L:=26) le_rfl SecondaryEpoch.contact6
def command (del : Bool) := if del then splitRemove else splitInsert
def write (del : Bool) := RegisterMap.program (command del) (editLayout (width+slots_) 26)

variable {u v : Desk} {S : Finset Point} {w peak : ℕ}

set_option maxRecDepth 4096

theorem work_extra (u : Desk) :
    (work u).extra=ChartIndex.retained (K:=width+slots_) (L:=26) u := rfl

def enter (u : Desk) (p : Point) : Desk :=
  (u.put (port 1) (.scalar p.1)).put (port 2) (.scalar p.2)

theorem enter_arg (u : Desk) (p : Point) : Argument (enter u p) p := by
  change (enter u p).reg (port 1)=_ ∧ (enter u p).reg (port 2)=_
  simp [enter,Store.put,show port (K:=(width+slots_)+26) 1 ≠ port 2 by decide]

theorem kept (u : Desk) (p : Point) :
    (work (enter u p)).extra=(work u).extra := by
  funext i
  have ne (b : Fin 9) : ChartIndex.persistent 26 i≠port b := by
    intro eq
    have h := congrArg Fin.val eq
    simp [ChartIndex.persistent,port] at h
    omega
  simp only [work_extra,ChartIndex.retained,enter,Store.put,Function.update_of_ne (ne _)]

theorem read_max (old : Readable a (work u).heap ((work u).extra (operand slots_ 1)))
    (big : 256≤j) (q : Ratio) (arg : Argument u (q.num,q.den)) :
    ∃v ans,maxRead.Runs u v (readTime j) (u.size+pathTime j) ∧ v.heap=u.heap ∧
      (work v).extra=(work u).extra ∧
      PointReply v ans ∧ DirectionalAnswer a.data.live q.value ans := by
  obtain ⟨addr,img,tree,res⟩ := old
  have call := ChartIndex.linked_runs (operand slots_ 1) (d:=25) (L:=26) (by decide)
    SecondaryEpoch.vertical6 u _ arg (35+(SecondaryEpoch.verticalRate+79)*pathTime j)
    (pathTime j) (DirectionalAnswer a.data.live q.value)
  apply call
  intro z heap ptr num den
  have eq : z.heap=(work u).heap := heap
  have rt : ChartIndex.Directory addr (Arena.project z.heap) (z.reg 0)
      (Sentinels.Symbolic.RecordKeys.Root.named a.book.tag a.data.idx.tree.root) := by
    change z.reg 0=(work u).extra (operand slots_ 1) at ptr
    rw [ptr,eq];exact tree
  obtain ⟨t,ans,run,out,correct,mem⟩ :=
    SecondaryEpoch.vertical6_runs (a.data.queries big) q z addr img (Directory.atRoot _ rt)
      num den (eq.symm ▸ res)
  rw [show z.size=u.size by rw [Store.size,heap];rfl] at run
  exact ⟨t,ans,run,mem,by cases ans <;> exact out,correct⟩

theorem read_contact (old : Readable a (work u).heap ((work u).extra (operand slots_ 1)))
    (big : 256≤j) (p : Point) (arg : Argument u p) :
    ∃v ans,touchRead.Runs u v (touchTime j) u.size ∧ v.heap=u.heap ∧
      (work v).extra=(work u).extra ∧
      PointReply v ans ∧ ContactResult a.data.live p ans := by
  obtain ⟨addr,img,tree,res⟩ := old
  have call := ChartIndex.linked_runs (operand slots_ 1) (d:=26) (L:=26) le_rfl
    SecondaryEpoch.contact6 u _ arg (20+(SecondaryEpoch.contactRate+68)*pathTime j)
    0 (ContactResult a.data.live p)
  apply call
  intro z heap ptr x y
  have eq : z.heap=(work u).heap := heap
  have rt : ChartIndex.Directory addr (Arena.project z.heap) (z.reg 0)
      (Sentinels.Symbolic.RecordKeys.Root.named a.book.tag a.data.idx.tree.root) := by
    change z.reg 0=(work u).extra (operand slots_ 1) at ptr
    rw [ptr,eq];exact tree
  obtain ⟨t,ans,run,mem,out,correct⟩ :=
    SecondaryEpoch.contact6_runs (a.data.queries big) p z addr img (Directory.atRoot _ rt)
      ⟨x,y⟩ (eq.symm ▸ res)
  rw [show z.size=u.size by rw [Store.size,heap];rfl] at run
  exact ⟨t,ans,run,mem,by cases ans <;> exact out,correct⟩


theorem usable (old : MarkedEditor hs j (core u) frame past a fee) :
    Readable a (work u).heap ((work u).extra (operand slots_ 1)) := by
  have ok := old.readable
  unfold core at ok
  have heap (w : WideStore 105) : (narrow w).heap=w.heap := rfl
  rw [port_unchanged,heap] at ok
  exact ok

end SplitSession

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
