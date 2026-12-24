module

public import DCH.Hull.ChartBucketRisePatchCascadeArenaInput
import Mathlib.Tactic

/-! Charge the read-only marker and preserve the represented heap and private registers. Every answer is returned in the public ports. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical
open Buckets (Config Fleet)
open Buckets.Renew.JournalAdapter (Work)
open Slot.Primary.Grove (Archived original)
open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
open ArenaChart
open PointerMachine.Reserve (Sealed high entryState)
local notation "slots_" => Buckets.Renew.JournalAdapter.InPlace.Expanded.W 105
variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {j N M n fee : ℕ}
  {a b : State hs baseHeap j} {past : Archived rep j} {R T : Finset Point}
  {frame : Rows 6} {big : 256≤j} {p : Point} {del : Bool}
set_option maxRecDepth 6000

namespace SplitSession.Allocated
variable {u v : Desk} {foreign outside : Finset ℕ}
open Buckets.Renew (width)
variable {x y : Local}
open Sentinels.Symbolic.RecordKeys
variable {caller new_ region : Rows 10} {home dest base₀ : Home}

open Marker (placed answered answered_reg answered_head query query_runs)

theorem result_regs {r : ℕ} (s : Host (9+r+4) 8) (v : Memory r 6) {ans : Option Point}
    (ok : PointReply v ans) : PointReply (K:=r+8) (answered s v) ans := by
  cases ans with
  | none => exact (answered_reg s v (port 0)).trans ok
  | some p => exact ⟨(answered_reg s v (port 0)).trans ok.1,(answered_reg s v (port 1)).trans ok.2.1,
      (answered_reg s v (port 2)).trans ok.2.2⟩

theorem restored_regs (s : Home) (z : Desk)
    (keep : (work z).extra=(work (placed s)).extra) :
    scrub (answered s z)=scrub s := by
  have eq : (desk (answered s z)).reg=z.reg := funext (answered_reg s z)
  have save : (work (desk (answered s z))).extra=(work z).extra :=
    congrArg (fun r => (work (PointerMachine.Store.mk r z.heap)).extra) eq
  exact scrub_ext rfl (answered_head ..) (save.trans keep)

theorem Resident.consult (ok : Resident home caller past a fee)
    (p : Point) (op : Code) (time peak : ℕ) (post : Option Point → Prop)
    (serve : ∀{y : Desk} {f : Rows 6}, MarkedEditor hs j (core y) f past a fee → Argument y p →
      ∃z ans,op.Runs y z time (y.size+peak) ∧ z.heap=y.heap ∧
        (work z).extra=(work y).extra ∧ PointReply z ans ∧ post ans) :
    ∃t ans,(query op).Runs (input home p) t (time+4) (home.size+1+peak) ∧
      scrub t=scrub home ∧ PointReply (K:=regs) t ans ∧ post ans := by
  have active := ok.given p
  obtain ⟨f,off,old⟩ := active.ready.begin_
  obtain ⟨z,ans,go,heap,save,reply,after⟩ := serve old (Allocated.given home p)
  have run := query_runs (input home p) op active.ready.closed go heap
  exact ⟨_,ans,run,(restored_regs _ z save).trans (scrub_argument _ _),result_regs _ _ reply,after⟩

end SplitSession.Allocated
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
