module

public import DCH.Hull.ChartBucketRisePatchTicketTransfer
import Mathlib.Tactic

/-! Partition the protected rows into immutable packet sources and mutable routing storage. This distinction survives opening subsequent primary journals. -/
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


def sourceRows (B : ArchiveRows) (own q : Rows 6) := mask B.rows (own.keys \ q.keys)

structure Buffer (a : State hs baseHeap j) (idx : Buckets.Epoch) (cs : List SCall)
    (t : Work 105) (k : Rows 6) (d : Config) (f : Fleet)
    (A B : ArchiveRows) (own q : Rows 6) (fb : FallbackRow) (keep : BlockImage j → Prop) : Prop where
  stored : Preserves A.rows B.rows
  cut : B.fallback=some fb
  reg : Registered bank a idx cs ⟨t.extra,k⟩ d f B (Shared own q keep)
  ready : ReadyQueue d (sourceRows B own q) fb (t.extra (bank.saved 19)) cs

def slice (d : Config) (f : Fleet) (k : Rows 6) (B : ArchiveRows) :=
  mask k (k.keys \ (d.area f ∪ B.rows.keys))

theorem slice_read (i) (hi : i∈d.area f ∪ B.rows.keys) :
    (slice d f k B).lookup i=k.lookup i := by
  rw [slice,mask_lookup,ite_eq_right (show i∉k.keys \ (d.area f ∪ B.rows.keys) from
    fun mem => (Finset.mem_sdiff.mp mem).2 hi)]

theorem slice_small (d : Config) (f : Fleet) (k : Rows 6) (B : ArchiveRows) :
    (frozen d f (slice d f k B)).keys⊆B.rows.keys := by
  simp only [slice,frozen,mask_keys,Finset.subset_iff,Finset.mem_sdiff,Finset.mem_union]
  tauto

theorem Buffer.held (buf : Buffer b idx cs t k d f A B own q fb more) :
    Preserves B.rows (frozen d f (slice d f k B)) ∧ ∀i∈B.rows.keys,i∉d.area f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,fixed,_⟩ := buf.reg.queue
  have away (i) (hit : i∈B.rows.keys) := (fixed.fixed i hit).1
  refine ⟨?_,away⟩
  intro i row rd
  have mem := Finmap.mem_of_lookup_eq_some rd
  rw [frozen,mask_lookup,ite_eq_right (away i mem),slice_read _ (Finset.mem_union_right _ mem)]
  exact fixed.read _ _ rd

theorem Buffer.registration (buf : Buffer b idx cs t k d f A B own q fb more) :
    Registered bank b idx cs ⟨t.extra,k⟩ d f B
      (Shared (slice d f k B) (sourceRows B own q) more) := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,fb_,book,owner,tracked,lay,off,contacts,
    sep,fixed,saved,tail⟩ := buf.reg.queue
  refine ⟨buf.reg.joint,buf.reg.align,buf.reg.valid,buf.reg.distinct,v,addr,td,dir,table,ids,x,w,H,mate,fb_,book,
    owner,tracked,lay,off,contacts,sep,fixed,⟨saved.1,?_⟩,tail⟩
  intro i hi inside
  rw [sourceRows,mask_keys]
  refine Finset.mem_sdiff.mpr ⟨slice_small d f k B ?_,?_⟩
  · rw [frozen,mask_keys]
    exact Finset.mem_sdiff.mpr ⟨inside,sep i (.inl hi)⟩
  · intro hit
    exact (Finset.mem_sdiff.mp hit).2 (saved.2 i hi (Finset.mem_sdiff.mp hit).1)

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
