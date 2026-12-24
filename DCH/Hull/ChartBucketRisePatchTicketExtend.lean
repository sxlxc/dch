module

public import DCH.Hull.ChartBucketRisePatchTicketAreas
import Mathlib.Tactic

/-! Recover every old chart row from the new protected partition, including the off-registry routing rows. Add the new publication packet without exposing a writable address as a source. -/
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


theorem Stored.covered
    (old : Stored a s own rest frame c f A q fb keep)
    (buf : Buffer b a.data.idx cs t k d f A B own q fb more) :
    Preserves (frozen c f own) B.rows := by
  intro i row rd
  obtain ⟨_,read⟩ := Finmap.mem_iff.mp (old.small (Finmap.mem_of_lookup_eq_some rd))
  have prior := retain own rest _ _ (old.archive.reads _ _ rd)
  have now := old.serving.read _ _ read
  cases Option.some.inj (now.symm.trans prior)
  exact buf.stored _ _ read

theorem Stored.extended
    (old : Stored a s own rest frame c f A q fb keep)
    (buf : Buffer b a.data.idx cs t k d f A B own q fb more)
    (update : Admission c d f (own ∪ rest) k)
    (lines : KeptLines c d) :
    Preserves own (slice d f k B) ∧ RetainedRows c d f own (slice d f k B) := by
  have more_ := old.covered buf
  have extra := old.grow buf update lines
  have same : ∀i∈own.keys,(slice d f k B).lookup i=own.lookup i := by
    intro i hi
    by_cases active : i∈c.area f
    · rw [slice_read _ (Finset.mem_union_left _ (extra active)),update.rows i active,
        Finmap.lookup_union_left hi]
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hi
    have earlier : (frozen c f own).lookup i=some row := by
      rw [frozen,mask_lookup,ite_eq_right active,rd]
    rw [rd]
    exact Buckets.PairPage.mask_keep _ _ _ _ (buf.held.1 _ _ (more_ _ _ earlier))
  refine ⟨fun _ _ rd => (same _ (Finmap.mem_of_lookup_eq_some rd)).trans rd,
    fun i hi _ => same i hi,?_,?_⟩
  · intro i hi free
    apply buf.held.2
    apply Buckets.Payload.kept more_
    rw [frozen,mask_keys];exact Finset.mem_sdiff.mpr ⟨hi,free⟩
  · intro i hi
    exact same _ (old.archive.index.joint.live (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩)))

theorem Stored.enlarged
    (old : Stored a s own rest frame c f A q fb keep)
    (buf : Buffer b a.data.idx cs t k d f A B own q fb more) :
    Preserves q (sourceRows B own q) ∧
    Preserves (sourceRows B own q) (frozen d f (slice d f k B)) ∧
    ∀i∈(sourceRows B own q).keys,i∈own.keys → i∈q.keys := by
  refine ⟨?_,?_,?_⟩
  · intro i row rd
    have off : i∉own.keys \ q.keys := fun mem =>
      (Finset.mem_sdiff.mp mem).2 (Finmap.mem_of_lookup_eq_some rd)
    rw [sourceRows,mask_lookup,ite_eq_right off]
    exact old.covered buf _ _ (old.saved _ _ rd)
  · exact fun _ _ rd => buf.held.1 _ _ (Buckets.PairPage.mask_keep _ _ _ _ rd)
  · rw [sourceRows,mask_keys]
    intro i mem hit
    by_contra absent
    exact (Finset.mem_sdiff.mp mem).2 (Finset.mem_sdiff.mpr ⟨hit,absent⟩)

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
