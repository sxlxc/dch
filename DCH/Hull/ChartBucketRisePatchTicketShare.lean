module

public import DCH.Hull.ChartBucketRisePatchTicketIssue
import Mathlib.Tactic

/-! No primary insertion can acquire an old routing row. The new command packet can therefore be read inside the next immutable source partition. -/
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


variable {w book rows book' : Rows 6} {H : Rows 9} {mate : ℕ→ℕ}
  {td : TicketTree.Directory} {xs : List ℕ} {fb_ : Option FallbackRow}

theorem shared_after
    (small : (frozen c f own).keys⊆A.rows.keys)
    (old : ∀i∈w,i∈own.keys → i∈q.keys)
    (guarded : Protected A h c f w book H mate td xs fb_)
    (fleet : Residents (hp:=baseHeap) c f idx h w book td xs)
    (heap : base=h ∪ frame)
    (post : Buckets.Lines.Returned base next w book rows book' i) :
    ∀i∈rows,i∈own.keys → i∈q.keys := by
  intro i hi hit
  by_cases prior : i∈w
  · exact old i prior hit
  have live : i∈h.keys ∧ i∉book := by
    by_cases region : i∈c.area f
    · exact ⟨fleet.joint.live region,fun h => fleet.away i (.inr (.inl h)) region⟩
    have mem := small (show i∈(frozen c f own).keys by
      rw [frozen,mask_keys];exact Finset.mem_sdiff.mpr ⟨hit,region⟩)
    exact ⟨Buckets.Payload.kept guarded.read mem,(guarded.fixed i mem).2.2.2.1⟩
  have appeared : i∈base.keys := by
    rw [heap,Finmap.keys_union];exact Finset.mem_union_left _ live.1
  exact False.elim ((post.off _ appeared ⟨prior,live.2⟩).1 hi)

theorem packet_kept
    (shared : ∀i∈rows,i∈own.keys → i∈q.keys) :
    Preserves (fixedRows H rows mate) (sourceRows (borrowed A (fixedRows H rows mate) fb) own q) := by
  intro i v rd
  have mem := Buckets.PairPage.mask_keep _ _ _ _ rd
  have off : i∉own.keys \ q.keys := fun hit =>
    (Finset.mem_sdiff.mp hit).2 (shared _ (Finmap.mem_of_lookup_eq_some mem) (Finset.mem_sdiff.mp hit).1)
  rw [sourceRows,mask_lookup,ite_eq_right off]
  exact retain _ _ _ _ rd

theorem older_kept
    (guarded : Protected A h c f w book H mate td xs (some fb))
    (extended : Protected (borrowed A rows fb) h c f w book H mate td xs (some fb)) :
    Preserves A.rows (borrowed A rows fb).rows := by
  intro i v rd
  have live : i∈(borrowed A rows fb).rows :=
    Finmap.mem_union.mpr (.inr (Finmap.mem_of_lookup_eq_some rd))
  obtain ⟨r,read⟩ := Finmap.mem_iff.mp live
  rw [read]
  exact (extended.read _ _ read).symm.trans (guarded.read _ _ rd)

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
