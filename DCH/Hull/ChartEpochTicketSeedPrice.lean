module

public import DCH.Hull.ChartEpochTicketEstablish
import Mathlib.Tactic

/-! The first report triggers no forced relocation. Bound the peak by the primary trace length and charged symbolic publication time. -/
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

open Buckets

/-- The single new line has no old owner. It cannot incur a transfer charge. -/
theorem seed_allowance {ticket : Point→ℕ}
    (ok : Stream.Legal c emptyIndex [] ticket [singletonReport p]) (M : ℕ) :
    allowance M c emptyIndex [] ticket [singletonReport p]=Stream.cost M c.exponent 1 1 0 := by
  let r := singletonReport p
  let m := Stream.inserted c emptyIndex [r]
  have nil_ : ∀i,m.db.links.actual.owner i=none := by
    intro i
    unfold m r
    rw [Buckets.First.inserted_eq (epoch:=emptyIndex) rfl ok]
    rfl
  have clear (i d) : Batch.failures c m [(i,d)]=[] := by
    have never (x) : Write.failure (Buckets.effect c m i x)=false := by
      cases x <;> simp [Buckets.effect,Write.failure,nil_,Buckets.decideChange]
    simp [Batch.failures,Write.forced,never]
  have no : Batch.failures c m (Stream.schedule c m ticket [r])=[] := by
    simp only [Stream.schedule,List.flatMap_cons,List.flatMap_nil,List.append_nil,Packet.chunkEdits]
    cases Buckets.Locate.destination c m r.lo r.hi with
    | none => rfl
    | some u => exact clear _ _
  change Stream.cost M c.exponent 1 1 (Batch.failures c m (Stream.schedule c m ticket [r])).length=_
  rw [no];rfl

def initialSpace (j front publishTime : ℕ) :=
  7*(334*front+38+86+44*publishTime)+8+1+(14*j^4+7)

theorem seed_space {front : ℕ}
    (old : Prepared a emptyIndex [.publish [] [singletonReport p]] s h c f A)
    (blank : c.pages=∅) (size : c.space h f≤334*front+38) :
    plantSpace c emptyIndex h [] [singletonReport p]≤
      initialSpace j front (one a emptyIndex (.publish [] [singletonReport p])).time := by
  have names := old.registry.naming
  have direct := JournalAdapter.clock_le a names.2.1 names.1 names.2.2 emptyIndex [] [singletonReport p]
  rw [first_space old.registry blank] at size
  unfold plantSpace Feed.allocation Feed.growth Buckets.spare initialSpace
  rw [names.2.2,show Stream.count [singletonReport p]=1 from rfl,List.length_nil]
  omega

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
