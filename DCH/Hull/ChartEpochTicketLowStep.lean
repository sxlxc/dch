module

public import DCH.Hull.ChartEpochTicketLowBound
import Mathlib.Tactic

/-! The same fixed insertion routine covers startup and all subsequent calls before the first rank carry. Charge against precisely the functional update on that input. -/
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

variable {u v tm : ℕ}

private theorem initial_bound {front clock tm : ℕ} (size : front+clock≤tm) :
    initialSpace j front clock ≤ insertionRoom j tm ∧
    7*initialSpace j front clock≤ insertionRoom j tm := by
  unfold insertionRoom initialSpace
  omega

private theorem recurring_bound {front clock tm : ℕ} (size : front+clock≤tm) :
    addSpace j front clock≤ insertionRoom j tm ∧ 334*front+45≤ insertionRoom j tm := by
  unfold insertionRoom initialSpace addSpace residentRoom
  omega

set_option maxRecDepth 4096 in
theorem Serving.low (factor : JournalAdapter.multiplier keyTime navTime=v)
    (old : Serving a s h c f A)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live)
    (arg : Argument s p) (slot : HasSlot a) (paired : PairedRoot a.data.idx) :
    let b := (a.add p big room fresh).ret
    let front := (emitAdd a p big room fresh).primary
    let clock := (batch b a.data.idx [.publish [] [singletonReport p]]).time
    LowResult s frame b (c.space h f+addSpace j front clock)
      (c.potential f a.data.idx+(addPrice v j front clock+3)) (c.space h f+(334*front+45)) := by
  obtain ⟨t,k,d,g,n,B,run,heap,sep,active,stop,layer_,pair,space,paid⟩ :=
    old.zeroed.add_leaf factor eq dis p big room fresh (zero_arg arg) slot paired
  have full := add_branch (old.check paired) run
  refine ⟨t,k,d,g,_,B,full,heap,sep,active,pair,stop,layer_,?_,?_⟩
  · rw [←Nat.add_assoc];exact space
  · rw [Nat.add_right_comm,←Nat.add_assoc];exact Nat.add_le_add_right paid _

set_option maxRecDepth 4096 in
theorem Low.step (first : plantRate keyTime navTime=u)
    (later : JournalAdapter.multiplier keyTime navTime=v) (compareTime : navTime=M)
    (old : Low hs j s frame a cap fee) (p : Point)
    (big : 256≤j) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live)
    (arg : Argument s p) (slot : HasSlot a) :
    let job := a.add p big room fresh
    let space := cap+insertionRoom j job.time
    LowResult s frame job.ret space (fee+(insertionScale u v*job.time+insertionSlack M*(j+1))) space := by
  cases old with
  | initial old eq =>
    subst frame
    have clock := initial_clock hs p big room fresh
    have bounds := initial_bound (j:=j) clock
    dsimp only
    rw [Nat.zero_add,Nat.zero_add]
    exact (old.low hs p big room fresh arg).enlarge bounds.1 (initial_bill clock first compareTime) bounds.2
  | live eq dis old paired =>
    have clock := add_clock a p big room fresh slot
    have bounds := recurring_bound (j:=j) clock
    exact (old.low later eq dis p big room fresh arg slot paired).enlarge
      (Nat.add_le_add_left bounds.1 _) (Nat.add_le_add_left (repeated_bill clock compareTime) _)
      (Nat.add_le_add_left bounds.2 _)

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
