module

public import DCH.Hull.ChartBucketRisePatchTicketSession
import Mathlib.Tactic

/-! Derive the guard on the executable marked editor from cached hits, or from room for all endpoint occurrences. The latter branch does not assume that any key is resident. -/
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

open Buckets.Seek (Cached order inserted_hit)
open Rise.ChildEdit.Ancestor (Fits)
open Rise.ChildEdit.Ancestor.InPlacePort (Allows allows_iff room_warm)

theorem cached_allows {v : Sentinels.Symbolic.Tree (l+1)}
    (live : idx.tree.root=.live (l+1) v)
    (cached : Cached idx.tree.extents (l+1) v)
    (ok : ∀x∈xs,order c x (l+1) v=.eq) :
    Allows c idx xs := by
  induction xs generalizing idx with
  | nil => trivial
  | cons x xs ih =>
    have found := ok x List.mem_cons_self
    refine ⟨?_,?_⟩
    · intro m u ptr
      have same := ptr.symm.trans live
      obtain rfl := Nat.succ.inj (Sentinels.Symbolic.Root.live.inj same).1
      obtain rfl := eq_of_heq (Sentinels.Symbolic.Root.live.inj same).2
      exact .inl found
    rw [inserted_hit live cached found]
    exact ih live cached (fun y mem => ok y (.tail _ mem))

theorem no_splits_hits (hit : Buckets.Renew.Available c idx rs) :
    splitRecords c idx (endpoints rs)=[] := by
  rcases hit with rfl|⟨_,_,live,cached,ok⟩
  · rfl
  exact (allows_iff ..).mp (cached_allows live cached ok)

theorem NoSplits.of_covered (hit : Covered a idx cs) : NoSplits a idx cs := by
  induction cs generalizing idx with
  | nil => trivial
  | cons cmd cs ih =>
    cases cmd with
    | erase => exact ih hit.tail
    | publish ids rs =>
      exact ⟨no_splits_hits (hit [] cs ids rs rfl (bookConfig a.book j) rfl),ih hit.tail⟩

theorem no_splits_room (a : State hs baseHeap j) (live : idx.tree.root=.live 1 z)
    (room : z.2.arity+2*births cs≤2*degree j) :
    NoSplits a idx cs ∧ ∃y : Parent,(batch a idx cs).ret.data.tree.root=.live 1 y ∧
      y.2.arity≤z.2.arity+2*births cs := by
  induction cs generalizing idx z with
  | nil => exact ⟨trivial,z,live,Nat.le_add_right ..⟩
  | cons cmd cs ih =>
    cases cmd with
    | erase i =>
      exact ih (idx:=(one a idx (.erase i)).ret.data) live room
    | publish ids rs =>
      rw [births,Nat.mul_add,←Nat.add_assoc] at room ⊢
      let d := bookConfig a.book j
      obtain ⟨accepted,y,root,size⟩ := room_warm (c:=d) (rs:=rs) live
        (show z.2.arity+2*rs.length≤2*degree j by omega) ids a.book.tag
      rw [JournalAdapter.project a (show d.point=_ from rfl) rfl rfl] at root
      obtain ⟨tail,last,ptr,cap⟩ := ih root (by omega)
      exact ⟨⟨((accepts_iff ..).mp accepted).2,tail⟩,last,ptr,by omega⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
