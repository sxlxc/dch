module

public import DCH.Hull.ChartEpochTicketCleanCarry
public import DCH.Hull.ChartEpochTicketReadPorts
import Mathlib.Tactic

/-! A postponed occurrence can rejoin the logical live set while still below the physical upper chain. Neither read program changes. -/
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


open Slot.Primary.Grove (Archived original)
variable {past : Archived rep j}

namespace Revived
open Envelope DeferredEdits

variable {R : Finset Point}

theorem active_iff (ok : Slot.Primary.Grove.Postponed a past)
    (pending : R⊆pendingPoints a past) (p : Point) :
    activity (a.data.live ∪ R) p=activity a.data.live p := by
  apply Set.Subset.antisymm
  · exact activity_antitone Finset.subset_union_left p
  rintro t ht q hq
  rcases Finset.mem_union.mp hq with h|h
  · exact ht q h
  exact dual_le_on_upperClosure (S:=a.data.live) ht _ (pending_below ok (pending h))

theorem directional (ok : Slot.Primary.Grove.Postponed a past)
    (pending : R⊆pendingPoints a past) {x : ℝ} {ans : Option Point}
    (correct : DirectionalAnswer a.data.live x ans) :
    DirectionalAnswer (a.data.live ∪ R) x ans := by
  cases ans with
  | none =>
    change a.data.live=∅ at correct
    have clear : R=∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      have below := pending_below ok (pending hq)
      simp [correct] at below
    simp [DirectionalAnswer,correct,clear]
  | some q =>
    refine ⟨Finset.mem_union_left _ correct.1,?_⟩
    rw [RightActive,active_iff ok pending]
    exact correct.2

theorem contact (ok : Slot.Primary.Grove.Postponed a past)
    (pending : R⊆pendingPoints a past) {p : Point} {ans : Option Point}
    (correct : ContactResult a.data.live p ans) :
    ContactResult (a.data.live ∪ R) p ans := by
  intro live
  have nonempty := (active_iff ok pending p) ▸ live
  obtain ⟨bound,stored⟩ := correct nonempty
  refine ⟨bound.trans ?_,fun q hq => ⟨Finset.mem_union_left _ (stored q hq).1,(stored q hq).2⟩⟩
  by_cases top : rightBound (a.data.live ∪ R) p=⊤
  · exact le_antisymm (by rw [top];exact le_top) (rightBound_anti Finset.subset_union_left p)
  obtain ⟨t,eq⟩ := WithTop.ne_top_iff_exists.mp top
  rw [←eq,rightBound_eq_iff nonempty,←active_iff ok pending p]
  exact (rightBound_eq_iff live).mp eq.symm


open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
variable {u : DeskState}

theorem read_max (old : StampedChart hs j (inside u) frame past a cap fee)
    (pending : R⊆pendingPoints a past) (big : 256≤j) (q : Ratio) (arg : Argument u (q.num,q.den)) :
    ∃v ans,readMax.Runs u v (readTime j) (u.size+pathTime j) ∧ v.heap=u.heap ∧
      (inside v).extra=(inside u).extra ∧
      PointReply v ans ∧ DirectionalAnswer (a.data.live ∪ R) q.value ans := by
  obtain ⟨v,ans,run,out,kept,reply,valid⟩ := old.low.readable.read_max (u:=u) big q arg
  exact ⟨v,ans,run,out,kept,reply,directional (chart_projection old) pending valid⟩

theorem read_contact (old : StampedChart hs j (inside u) frame past a cap fee)
    (pending : R⊆pendingPoints a past) (big : 256≤j) (p : Point) (arg : Argument u p) :
    ∃v ans,readContact.Runs u v (touchTime j) u.size ∧ v.heap=u.heap ∧
      (inside v).extra=(inside u).extra ∧
      PointReply v ans ∧ ContactResult (a.data.live ∪ R) p ans := by
  obtain ⟨v,ans,run,out,kept,reply,valid⟩ := old.low.readable.read_contact (u:=u) big p arg
  exact ⟨v,ans,run,out,kept,reply,contact (chart_projection old) pending valid⟩

end Revived

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
