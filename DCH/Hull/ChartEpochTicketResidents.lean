module

public import DCH.Hull.ChartEpochTicketAgain
public import DCH.Hull.ChartEpochTicketReplay
import Mathlib.Tactic

/-! Publications that already have all their endpoint keys in the hierarchy. Compute the allowance from the actual line transfers of each successive state. -/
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

inductive Resident (a : State hs baseHeap j) (c : Config) :
    Buckets.Epoch → List SCall → ℕ → ℕ → Prop where
  | nil (idx : Buckets.Epoch) : Resident a c idx [] 0 0
  | cons {ids : List ℕ} {rs : List Sentinels.Symbolic.Report} {idx : Buckets.Epoch}
      {cs : List SCall} {fee n : ℕ}
      (history : ∀ᶠ η in PositiveLimit,Nonempty
        (PublicationEntry baseHeap.toVerticalHeap a.book.decode a.book.tag j idx ids rs η))
      (found : Buckets.Renew.Available c idx rs)
      (tail : Resident a c (one a idx (.publish ids rs)).ret.data cs fee n) :
      Resident a c idx (.publish ids rs::cs)
        (allowance navTime c idx ids a.book.tag rs+fee) (ids.length+Buckets.Stream.count rs+n)

theorem relabelFailures (c : Config) (e : Buckets.Batch.Extras)
    (idx : Buckets.Epoch) (xs : Buckets.Batch.Edits) :
    Buckets.Batch.failures c idx xs=Buckets.Batch.failures (atExtra c e) idx xs := by
  obtain ⟨_,left,right⟩ := ((Buckets.Batch.failures_real c idx xs).and
    (Buckets.Batch.failures_real (atExtra c e) idx xs)).exists
  exact left.trans right.symm

theorem relabelAllowance (c : Config) (e : Buckets.Batch.Extras)
    (idx : Buckets.Epoch) (ids : List ℕ) (ticket : Point → ℕ) (rs : List Sentinels.Symbolic.Report) :
    allowance navTime c idx ids ticket rs=allowance navTime (atExtra c e) idx ids ticket rs := by
  unfold allowance
  dsimp only
  rw [relabelFailures c e]
  rfl

theorem Resident.relabel (old : Resident a c idx cs fee n) (e : Buckets.Batch.Extras) :
    Resident a (atExtra c e) idx cs fee n := by
  induction old with
  | nil => exact .nil _
  | cons history found _ ih =>
    rw [relabelAllowance c e]
    exact .cons history found ih

def residentRoom (j n time : ℕ) := 8*n+2+(14*j^4+7)+time
def residentRate := JournalAdapter.multiplier keyTime navTime+21

theorem resident_peak (names : Registered bank a idx cs ⟨s.extra,h⟩ c f B)
    (ids : List ℕ) (rs : List Sentinels.Symbolic.Report) :
    maximum c idx h f ids rs≤c.space h f+
      residentRoom j (ids.length+Buckets.Stream.count rs) (one a idx (.publish ids rs)).time := by
  obtain ⟨tags,decode,level⟩ := names.naming
  have cost := JournalAdapter.clock_le a decode tags level idx ids rs
  unfold maximum Buckets.Stream.maximum Buckets.Renew.peak Buckets.spare residentRoom
  rw [level]
  omega

theorem Isolated.stop {keep : BlockImage j → Prop} (old : Isolated a idx [] s h c f B fb keep) :
    ∃t,machine.Checked s t 6 s.size ∧ t.heap=s.heap ∧ t.extra=s.extra ∧
      Isolated a idx [] t h c f B fb keep := by
  obtain ⟨v,init_,start,priv,flag⟩ := machine.flag_runs s
  have stop := flag.test
  have done : v.extra machine.cursor=.nil := by rw [priv,pointer];exact old.registry.stop
  simp only [done,ne_eq,not_true_eq_false,decide_false] at stop
  have size : v.size=s.size := congrArg (fun h => h.keys.card) start
  exact ⟨v,⟨v,1,init_,(Routine.while_done stop).mono le_rfl size.le,le_rfl,le_rfl⟩,
    start,priv,old.transfer priv⟩


end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
