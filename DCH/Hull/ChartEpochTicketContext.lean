module

public import DCH.Hull.ChartEpochTicketRepeatPublish
public import DCH.Hull.ChartGroupNativeCharges
import Mathlib.Tactic

/-! Project the tagged history at every position in the linked queue. Endpoint availability is tested on the corresponding intermediate tree. -/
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

open Maintenance Perturb Filter
variable {η : ℝ}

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

/-- The execution prefix, including any erasures, determines the actual pre-publication index. -/
def Receipts (a : State hs baseHeap j) (idx : Buckets.Epoch) (cs : List SCall) :=
  ∀ (pre tail : List SCall) ids rs,cs=pre++(.publish ids rs::tail) →
    ∀ᶠ η in PositiveLimit,Nonempty (PublicationEntry baseHeap.toVerticalHeap
      a.book.decode a.book.tag j (batch a idx pre).ret.data ids rs η)

theorem Receipts.add (a : State hs baseHeap j) (p : Point) (big : 256≤j) (room fresh) :
    Receipts (a.add p big room fresh).ret a.data.idx (emitAdd a p big room fresh).journal.ret :=
  fun _ _ _ _ cut => add_entry a p big room fresh cut

theorem Receipts.erase (a : State hs baseHeap j) (p : Point) (big : 256≤j) (live) :
    Receipts (a.erase p big live).ret a.data.idx (emitErase a p big live).journal.ret :=
  fun _ _ _ _ cut => erase_entry a p big live cut

theorem Receipts.tail (old : Receipts a idx (cmd::cs)) :
    Receipts a (one a idx cmd).ret.data cs := by
  intro pre rest ids rs cut
  exact old (cmd::pre) rest ids rs (by rw [cut];rfl)

theorem Receipts.legal (old : Receipts a idx (.publish ids rs::cs))
    (entry : Registered bank a idx (.publish ids rs::cs) ⟨s.extra,h⟩ c f B) :
    Buckets.Stream.Legal c idx ids a.book.tag rs :=
  publication_legal entry (old [] cs ids rs rfl)

def Covered (a : State hs baseHeap j) (idx : Buckets.Epoch) (cs : List SCall) :=
  ∀ (pre tail : List SCall) ids rs,cs=pre++(.publish ids rs::tail) →
    ∀ c : Config,c.tag=a.book.tag → Buckets.Renew.Available c (batch a idx pre).ret.data rs

theorem Covered.tail (old : Covered a idx (cmd::cs)) :
    Covered a (one a idx cmd).ret.data cs := by
  intro pre rest ids rs cut
  exact old (cmd::pre) rest ids rs (by rw [cut];rfl)

def Publications (cs : List SCall) := ∀cmd ∈ cs,∃ids rs,cmd=.publish ids rs

theorem Publications.add (a : State hs baseHeap j) (p : Point) (big : 256≤j) (room fresh) :
    Publications (emitAdd a p big room fresh).journal.ret := by
  have queue := Epoch.Group.Native.queue_meaning a p big room fresh
  dsimp only at queue
  rw [←queue]
  intro cmd mem
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨_,_,rfl⟩

theorem Receipts.resident (old : Receipts a idx cs) (all : Publications cs)
    (hits : Covered a idx cs) (name : c.tag=a.book.tag) :
    ∃fee n,Resident a c idx cs fee n := by
  induction cs generalizing idx with
  | nil => exact ⟨_,_,.nil _⟩
  | cons cmd cs ih =>
    obtain ⟨ids,rs,rfl⟩ := all cmd List.mem_cons_self
    obtain ⟨_,_,tail⟩ := ih old.tail (fun x hx => all x (.tail _ hx)) hits.tail
    exact ⟨_,_,.cons (old [] cs ids rs rfl) (hits [] cs ids rs rfl c name) tail⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
