module

public import DCH.Hull.ChartEpochTicketMarkedHidden
import Mathlib.Tactic

/-! Postponing a deletion returns the full physical forest, queried through its live projection. The potential includes the same tagged and secondary credits as every other terminal call. -/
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

open Slot.Primary.Grove (Archived ArchivedForest Postponed Deferred)
variable {shape other : Shape j}

theorem RootedChart.imply (old : RootedChart hs j s frame shape a cap fee)
    (step : ∀d db m H,shape d db m H → other d db m H) :
    RootedChart hs j s frame other a cap fee := by
  cases old with
  | initial cold eq clear => exact .initial cold eq fun _ _ _ _ => step _ _ _ _ (clear ..)
  | live eq dis active pair => exact .live eq dis (active.imply step) pair

theorem RootedChart.deferred (old : RootedChart hs j s frame (Mixed.forest a) a cap fee) :
    RootedChart hs j s frame (Deferred a) a cap fee :=
  old.imply fun _ _ _ _ forest => forest.defer

private theorem hidden_payment {before after pre post x y w price rate clock add scale fee : ℕ}
    (base : w+after≤before+price) (tagged : clock+post≤pre+rate)
    (extra : fee+y≤x+add) :
    w+(after+scale*post+y)≤before+scale*pre+x+(price+scale*rate+add) := by
  have mul := Nat.mul_le_mul_left scale ((Nat.le_add_left post clock).trans tagged)
  rw [Nat.mul_add] at mul
  omega

set_option maxRecDepth 4096 in
theorem RootedChart.postpone (old : RootedChart hs j s frame shape a cap fee)
    (rates : Rates) (p : Point) (big : 256≤j) (live : p∈a.data.live)
    (arg : Argument s p) (alt : Routine 37 6) (hidden : ¬Visible a p live) :
    let b := (a.erase p big live).ret
    ∃t m w q,(eraseWith alt).Runs s t w (cap+1+reserve j+frame.keys.card) ∧
      RootedChart hs j t frame shape b m q ∧ m≤cap+1 ∧
      w+rates.fullCredit b q≤rates.fullCredit a fee+rates.pruneBudget hs j := by
  cases old with
  | initial _ _ => exact (Finset.notMem_empty _ live).elim
  | live eq dis active pair =>
    obtain ⟨t,k,g,n,run,heap,sep,new,_,_,size,paid⟩ :=
      active.postpone eq dis p big live arg alt hidden
    have orig := active.serving.room eq
    refine ⟨t,_,n,_,run.mono le_rfl (by omega),.live heap sep new (pair.hidden p big live hidden),size,
      hidden_payment (scale:=rates.scale) (price:=removePrice j) ?_
        (a.erase_ok p big live base_mono).2.2 (extraCredit.erase a rates.comparison p big live)⟩
    unfold removePrice
    omega

theorem RootedChart.erase_deferred (old : RootedChart hs j s frame (Deferred a) a cap fee)
    (rates : Rates) (p : Point) (big : 256≤j) (live : p∈a.data.live)
    (arg : Argument s p) (alt : Routine 37 6) (hidden : ¬Visible a p live) :
    let b := (a.erase p big live).ret
    ∃t m w q,(eraseWith alt).Runs s t w (cap+1+reserve j+frame.keys.card) ∧
      RootedChart hs j t frame (Deferred b) b m q ∧ m≤cap+1 ∧
      w+rates.fullCredit b q≤rates.fullCredit a fee+rates.pruneBudget hs j := by
  obtain ⟨t,m,w,q,run,forest,size,paid⟩ := old.postpone rates p big live arg alt hidden
  exact ⟨t,m,w,q,run,forest.imply (fun _ _ _ _ h => h.hidden p big live hidden),size,paid⟩

end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
