module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverScrub
import Mathlib.Tactic

/-! Use the read-only query barrier with the widened release and revival registers. -/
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
open Buckets.Renew (width)
local notation "narrow" => Buckets.Renew.JournalAdapter.InPlace.Expanded.project
open SplitSession.Allocated.Marker (placed answered answered_reg answered_head query query_runs)
namespace Recover
variable {u v z : Machine} {S : Finset Point} {count time peak : ℕ}

namespace Framed
open ArenaChart
open PointerMachine.Reserve (Sealed high entryState)
variable {foreign outside : Finset ℕ} {x y : Tracked.Memory8}

variable {caller new_ region : Rows 10} {home dest base₀ : Home}

set_option maxRecDepth 6000

abbrev regs := (width+slots_)+26+24+8

theorem scrub_argument (s : Home) (p : Point) : scrub (input s p)=scrub s := by
  have eq : (scrub (input s p)).reg=(scrub s).reg := by
    funext i
    rw [cleaned,cleaned]
    split_ifs with hi
    · have le := input_index hi
      have n1 : i≠Arena.port (Arena.port (1 : Fin total)) :=
        fun e => (by rw [e] at le;exact (by decide : ¬9≤1) le)
      have n2 : i≠Arena.port (Arena.port (2 : Fin total)) :=
        fun e => (by rw [e] at le;exact (by decide : ¬9≤2) le)
      simp only [input,Store.put,Function.update_of_ne n2,Function.update_of_ne n1]
    rfl
  exact congrArg (fun g => PointerMachine.Store.mk g s.heap) eq

theorem result_regs (s : Home) (v : Machine) {ans : Option Point}
    (ok : PointReply (bank v) ans) : PointReply (K:=regs) (answered s v) ans := by
  cases ans with
  | none => exact (answered_reg s v 0).trans ok
  | some p => exact ⟨(answered_reg s v 0).trans ok.1,(answered_reg s v 1).trans ok.2.1,
      (answered_reg s v 2).trans ok.2.2⟩

theorem reg_eq (s : Home) (v : Machine) :
    (core (answered s v)).reg=v.reg := funext (answered_reg s v)

theorem restored_regs (s : Home) (z : SplitSession.Desk)
    (keep : (SplitSession.work z).extra=(work (placed s)).extra) :
    scrub (answered s (z.extend (up (placed s))))=scrub s := by
  let y := z.extend (up (placed s))
  have regs : Held (placed s) y := by
    refine ⟨?_,banked _ _⟩
    unfold work y;rw [bank_back];exact keep
  have same : Held y (core (answered s y)) := held_of_reg (reg_eq _ _)
  exact scrub_ext rfl (answered_head ..) ⟨same.chart.trans regs.chart,
    same.table.1.trans regs.table.1,same.table.2.trans regs.table.2,
    same.table.3.trans regs.table.3⟩

set_option maxHeartbeats 1200000 in
theorem Resident.consult (ok : Resident home caller past a fee R n)
    (p : Point) (op : Routine (depth+26) 6) (time peak : ℕ) (post : Option Point → Prop)
    (serve : ∀{y : Machine} {f : Rows 6}, Ready y f past a fee R n → Given y p →
      ∃z : SplitSession.Desk,∃ans,op.Runs (bank y) z time (y.size+peak) ∧
        z.heap=y.heap ∧ (SplitSession.work z).extra=(work y).extra ∧ PointReply z ans ∧ post ans) :
    ∃t ans,(query (op.bank 24)).Runs (input home p) t (time+4) (home.size+1+peak) ∧
      scrub t=scrub home ∧ PointReply (K:=regs) t ans ∧ post ans := by
  let m := input home p
  let y := placed m
  have active := ok.given p
  obtain ⟨f,off,old⟩ := active.ready.begin_
  have arg : Given y p := by
    unfold y SplitSession.Allocated.Marker.placed m
    rw [logical_input,entry_input]
    exact argument _ _
  obtain ⟨z,ans,go,heap,save,reply,after⟩ := serve old arg
  have run := query_runs m (op.bank 24) active.ready.closed (bank_run (u:=y) go) heap
  refine ⟨_,ans,run,(restored_regs m z save).trans (scrub_argument _ _),result_regs _ _ ?_,after⟩
  rw [bank_back];exact reply

end Framed
end Recover
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
