module

public import DCH.Hull.ChartEpochTicketSelect
import Mathlib.Tactic

/-! Pass the same representation through every insertion before the first rank carry. Saved registers and the disjoint caller heap are part of the call boundary. -/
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

inductive Low (hs : Merger.Spec ops rep φ C) (j : ℕ) (s : Work 105) (frame : Rows 6) :
    State hs baseHeap j → ℕ → ℕ → Prop where
  | initial (old : Cold s j) (eq : s.heap=frame) : Low hs j s frame (startState hs j) 0 0
  | live {a : State hs baseHeap j} {h : Rows 6} {c : Config} {f : Fleet} {A : ArchiveRows}
      (eq : s.heap=h ∪ frame) (apart : h.Disjoint frame) (old : Serving a s h c f A)
      (pair : PairedRoot a.data.idx) : Low hs j s frame a (c.space h f) (c.potential f a.data.idx)

theorem Low.argument (old : Low hs j s frame a cap fee) (p : Point) :
    Low hs j (nextRequest s p) frame a cap fee := by
  cases old with
  | initial cold eq =>
    refine .initial ⟨?_,?_⟩ eq <;> rw [next_private]
    · exact cold.level
    · exact cold.empty
  | live eq dis active pair => exact .live eq dis (active.nextRequest p) pair

def LowResult (s : Work 105) (frame : Rows 6) (b : State hs baseHeap j)
    (space work live : ℕ) : Prop :=
  ∃t k d g n B,add.Runs s t n (space+frame.keys.card) ∧
    t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Serving b t k d g B ∧ PairedRoot b.data.idx ∧
    t.extra machine.cursor=.nil ∧ Layer mutableBase j b.data.idx b.book.tag (Arena.project k) d.root ∧
    d.space k g≤live ∧ n+d.potential g b.data.idx≤work

theorem LowResult.enlarge {work space live work' space' live' : ℕ}
    (old : LowResult s frame a space work live)
    (size : space≤space') (cost : work≤work') (room : live≤live') :
    LowResult s frame a space' work' live' := by
  obtain ⟨t,k,d,g,n,B,run,heap,apart,active,pair,stop,layer_,bound,paid⟩ := old
  exact ⟨t,k,d,g,n,B,run.mono le_rfl (Nat.add_le_add_right size _),heap,apart,active,pair,stop,
    layer_,bound.trans room,paid.trans cost⟩

theorem add_clock (a : State hs baseHeap j) (p : Point) (big room fresh)
    (slot : HasSlot a) :
    let b := (a.add p big room fresh).ret
    (emitAdd a p big room fresh).primary+
      (batch b a.data.idx [.publish [] [singletonReport p]]).time ≤ (a.add p big room fresh).time := by
  have paid := (add_exact a p big room fresh).price
  unfold Journal.publish at paid
  rw [single_journal a p big room fresh slot] at paid
  unfold Plan.front at paid
  unfold batch
  omega

set_option maxRecDepth 4096 in
theorem Cold.low (hs : Merger.Spec ops rep φ C) (old : Cold s j)
    (p : Point) (big : 256≤j) (room : (startState hs j).data.count+1≤2^(j+1))
    (fresh : p∉(startState hs j).data.live) (arg : Argument s p) :
    let a := startState hs j
    let b := (a.add p big room fresh).ret
    let front := (emitAdd a p big room fresh).primary
    let clock := (one b emptyIndex (.publish [] [singletonReport p])).time
    LowResult s s.heap b (initialSpace j front clock)
      (initialPrice j front clock+3) (7*initialSpace j front clock) := by
  obtain ⟨_,_,t,k,d,g,n,B,run,heap,sep,active,stop,_,layer_,_,pair,space,paid⟩ :=
    old.zeroed.add hs p big (zero_arg arg)
  have full := add_branch old.check run
  refine ⟨t,k,d,g,_,B,full.mono le_rfl ?_,heap,sep,active,PairedRoot.of_first pair,stop,
    layer_,?_,?_⟩
  · exact (Nat.add_comm _ _).le
  · exact space
  · rw [Nat.add_right_comm]
    exact Nat.add_le_add_right paid _

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
