module

public import DCH.Hull.ChartBucketRisePatchTicketPrice
import Mathlib.Tactic

/-! A single test on the final symbolic directory covers an arbitrary number of physical calls, including endpoint misses. A first split increases the height, and no later command can reduce it. -/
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


open Rise.ChildEdit.Ancestor.InPlacePort (splitRecords accepts_iff actual_root)
open Rise (interim)
open Sentinels.Symbolic (Leaf endpoints)
variable {x : Leaf} {xs : List Leaf}

open Buckets.Seek (order order_node order_leaf)
open Rise.ChildEdit.Ancestor (Fits)
open Rise.ChildEdit.Ancestor.InPlacePort (fit_events allows_iff)

def Shallow (idx : Buckets.Epoch) :=
  ∀n t,idx.tree.root=.live n t → n≤1

theorem Shallow.before_key (last : Shallow (Buckets.Split.inserted c idx x)) :
    Shallow idx := by
  intro m node root
  unfold Shallow at last
  simp only [Buckets.Split.inserted,Sentinels.Symbolic.insertKey,Sentinels.Symbolic.put,root] at last
  split at last
  · exact last _ _ rfl
  · exact (Nat.le_succ _).trans (last _ _ rfl)

theorem Shallow.fits (last : Shallow (Buckets.Split.inserted c idx x)) :
    Fits c idx x := by
  intro k node root
  have height := last.before_key (k+1) node root
  have zero : k=0 := by omega
  subst k
  by_cases hit : order c x 1 node=.eq
  · exact .inl hit
  right
  change node.2.arity<2*degree c.exponent
  by_contra full
  have batch := Buckets.Seek.Up.local_batch (epoch:=idx) idx.tree.fresh rfl hit
  obtain ⟨l,r,eq⟩ := Buckets.Seek.Up.pair idx x (order c x 1 node) (Nat.le_of_not_lt full)
  rw [eq] at batch
  unfold Shallow at last
  simp only [Buckets.Split.inserted,Sentinels.Symbolic.insertKey,Sentinels.Symbolic.put,root,
    batch,Sentinels.Symbolic.attach] at last
  exact (by decide : ¬2≤1) (last _ _ rfl)

theorem Shallow.before_keys (last : Shallow (interim c idx xs)) :
    Shallow idx ∧ splitRecords c idx xs=[] := by
  induction xs generalizing idx with
  | nil => exact ⟨last,rfl⟩
  | cons x xs ih =>
    obtain ⟨prior,tail⟩ := ih (idx:=Buckets.Split.inserted c idx x) last
    exact ⟨prior.before_key,by rw [splitRecords,(fit_events ..).mp prior.fits,tail];rfl⟩

theorem Shallow.before_publish (last : Shallow (one a idx (.publish ids rs)).ret.data) :
    Shallow idx ∧ splitRecords (bookConfig a.book j) idx (endpoints rs)=[] := by
  let d := bookConfig a.book j
  apply Shallow.before_keys
  unfold Shallow at *
  rw [←JournalAdapter.project (c:=d) a rfl rfl rfl,actual_root] at last
  exact last

theorem Shallow.before_batch (last : Shallow (batch a idx cs).ret.data) :
    Shallow idx ∧ NoSplits a idx cs := by
  induction cs generalizing idx with
  | nil => exact ⟨last,trivial⟩
  | cons cmd cs ih =>
    obtain ⟨prior,tail⟩ := ih (idx:=(one a idx cmd).ret.data) last
    cases cmd with
    | erase i => exact ⟨prior,tail⟩
    | publish ids rs =>
      obtain ⟨before,none⟩ := prior.before_publish
      exact ⟨before,none,tail⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
