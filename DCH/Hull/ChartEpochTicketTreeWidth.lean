module

public import DCH.Hull.ChartSlotGroveBalanceSize
public import DCH.Hull.ChartEpochTicketRooted
import Mathlib.Tactic

/-! Check capacity at the affected rank, without restricting unrelated blocks. -/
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


open JoinDelete (inputsAt)
open Epoch.Group
variable {S T : Finset Point} {right : Bool} {live : p∈a.data.live}
  {scope : Option (Finset ℕ)}


open Parametric.Outer Kinetic.Tournament
namespace Mixed

namespace Forest

/-- Either the entire set fits, or every block reached so far fits.
The latter bound uses all attempted promotions, including intermediate
ones which do not survive in the directory. -/
def Fits (j size n : ℕ) :=
  size<2*rankBudget j ∨ ∃k,n<degree j^(k+1) ∧ degree j^k<2*rankBudget j

theorem Fits.short (big : 256≤j) (a : State hs baseHeap j) (p : Point)
    (room fresh) (fits : Fits j (a.data.live.card+1) (a.data.count+1)) :
    ShortQueue j (emitAdd a p big room fresh).journal.ret := by
  rcases fits with few|⟨k,lim,small⟩
  · exact ShortQueue.add a p big room fresh few
  have queue := Native.queue_meaning a p big room fresh
  dsimp only at queue
  rw [←queue]
  intro cmd hc
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
  refine ⟨_,x.2,rfl,?_⟩
  rcases List.mem_cons.mp hx with rfl|mem
  · change 1<2*rankBudget j
    have pos : 0<rankBudget j := Nat.add_pos_left (by decide) _
    omega
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
  exact (Balance.birth_width a p big room fresh lim b hb).trans_lt small

theorem Fits.target (big : 256≤j) (a : State hs baseHeap j) (p : Point)
    (live : p∈a.data.live) (fits : Fits j a.data.live.card a.data.count) :
    (Owner.removedLines a p live).card<2*rankBudget j := by
  rcases fits with few|⟨k,lim,small⟩
  · exact (Finset.card_le_card (Lifted.slot_subset a.data.frame _)).trans_lt few
  exact (Balance.width a big p live lim).trans_lt small

end Forest

end Mixed

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
