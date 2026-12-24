module

public import DCH.Hull.ChartEpochTicketRootedSequence
public import DCH.Hull.ChartSlotGroveEntry
import Mathlib.Tactic

/-! Starting from null registers, every promotion preserves the actual hierarchy of child mergers and downward links across the complete publication queue. -/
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

open LowHistory (Request Runs result issued)

variable {xs : List Request} {r₀ : Rates}


open Parametric.Outer
open Kinetic.Tournament

variable {roots : State hs baseHeap j → Shape j}
namespace Mixed

abbrev forest (a : State hs baseHeap j) : Shape j := Slot.Primary.Grove.Cover a

theorem forest_step (hs : Merger.Spec ops rep φ C) (big : 256≤j) :
    ClosedAdds (hs:=hs) forest big := by
  intro a p room fresh d db ids m w frame H mate c prior s wait eq dis cards x y arg handle active
  exact Slot.Primary.Grove.packed_entry_fresh a p big room fresh prior s wait eq dis cards x y arg handle active

theorem forest_burst (hs : Merger.Spec ops rep φ C) (big : 256≤j) (old : Cold s j)
    (ps : List Point) (distinct : ps.Nodup) (few : ps.length<2*rankBudget j) :
    ∃t w,∃ b : State hs baseHeap j,∃m q,Runs s t w (s.size+w) (insertions ps) ∧
      RootedChart hs j t s.heap (forest b) b m q ∧ b.data.live=ps.toFinset ∧ b.data.count=ps.length ∧
      w+measured.fullCredit b q≤measured.credit (startState hs j) 0+
        budget measured hs j (insertions ps) := by
  apply marked_burst hs big old (forest_step hs big) _ ps distinct few
  intro d db m H r hr
  exact (List.not_mem_nil hr).elim

theorem forest_carry (hs : Merger.Spec ops rep φ C) (old : Cold s 256)
    (ps : List Point) (distinct : ps.Nodup) (len : ps.length=33) :
    ∃t w,∃ b : State hs baseHeap 256,∃m q,Runs s t w (s.size+w) (insertions ps) ∧
      RootedChart hs 256 t s.heap (forest b) b m q ∧ b.data.live=ps.toFinset ∧
      b.data.frame.epoch.head.ranks.map List.length=[1,1] ∧
      w+measured.fullCredit b q≤measured.credit (startState hs 256) 0+
        budget measured hs 256 (insertions ps) := by
  have size : degree 256=32 := by decide
  have upper : rankBudget 256=52 := by decide
  obtain ⟨t,w,b,m,q,run,next,live,count,paid⟩ :=
    forest_burst hs le_rfl old ps distinct (by rw [len,upper];decide)
  have shape := rank_sizes b (by rw [count,len,size];decide)
  rw [count,len,size] at shape
  exact ⟨t,w,b,m,q,run,next,live,shape,paid⟩

end Mixed
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
