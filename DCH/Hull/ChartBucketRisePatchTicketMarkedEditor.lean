module

public import DCH.Hull.ChartBucketRisePatchTicketStart
public import DCH.Hull.ChartEpochTicketCleanRestore
public import DCH.Hull.ChartEpochTicketCleanPoints
import Mathlib.Tactic

/-! The marked editor uses a single cold or warm insertion dispatch and a single deletion dispatch, with no restriction on the height of the endpoint tree. -/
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


namespace Mutable
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor (Endpoint)
open Buckets.Renew.JournalAdapter.InPlace (degreeLane)
open Buckets.Renew.JournalAdapter.InPlace.Unified (Available Accepts command_runs)
variable {keep : BlockImage j → Prop} {N : ℕ}
local notation "IP" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.Published
local notation "amount" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.amount
local notation "capacity" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.capacity

variable {b : State hs baseHeap j} {src_ after oldFrame : Rows 6}
  {more : BlockImage j → Prop}


open Slot.Primary.Grove (Archived original)
open Slot.Primary.Grove.Historical (Fresh)
variable {past target : Archived rep j}


def insertMarked := Routine.seq (port 0) ((Assignment.clear (port (K:=width+105) 0)).routine 6)
  (Routine.branch checkRoot createMarked appendMarked)

theorem insertMarked_runs {value : Bool} (test : checkRoot.target (zero s)=some value)
    (exec : (if value then createMarked else appendMarked).Runs (zero s) t n cap) :
    insertMarked.Runs s t (n+3) (s.size+(n+3)) := by
  have clear : ((Assignment.clear (port 0)).routine 6).Runs s (zero s) 1 s.size :=
    Assignment.runs (a:=.clear (port 0)) (s:=s) rfl
  have run := Routine.branch_runs (P:=createMarked) (Q:=appendMarked) test exec
  have bound : s.size≤cap := exec.input_size
  exact ((Routine.seq_runs (port 0) clear run).mono
    (by omega : 1+1+(n+1)≤n+3) (max_le bound (max_le bound le_rfl))).peak_by_time

inductive MarkedEditor (hs : Merger.Spec ops rep φ C) (j : ℕ) (s : Work 105) (frame : Rows 6) :
    Archived rep j → State hs baseHeap j → ℕ → Prop where
  | initial (old : Cold s j) (eq : s.heap=frame) :
      MarkedEditor hs j s frame (original (startState hs j)) (startState hs j) 0
  | active {a : State hs baseHeap j} {own rest : Rows 6} {c : Config} {f : Fleet} {A : ArchiveRows}
      {q : Rows 6} {fb : FallbackRow} {past : Archived rep j}
      (old : Stored a s own rest frame c f A q fb (StoredMarks a past))
      (live : a.data.idx.tree.root≠.empty) :
      MarkedEditor hs j s frame past a (c.potential f a.data.idx)

theorem MarkedEditor.argument (old : MarkedEditor hs j s frame past a fee) (p : Point) :
    MarkedEditor hs j (nextRequest s p) frame past a fee := by
  cases old with
  | initial cold eq =>
    refine .initial ⟨?_,?_⟩ eq <;> rw [next_private]
    · exact cold.level
    · exact cold.empty
  | active stored live => exact .active (stored.relocate rfl (next_private ..)) live

theorem MarkedEditor.history (old : MarkedEditor hs j s frame past a fee) :
    Slot.Primary.Grove.Postponed a past := by
  cases old with
  | initial => exact .start _
  | active stored _ => exact stored.history

theorem Stored.pending_add
    (old : Stored a s own rest frame c f A q fb (StoredMarks a past))
    (new_ : Fresh a past p) (big room fresh_) :
    pendingPoints (a.add p big room fresh_).ret
      (Slot.Primary.Grove.Historical.after a past p big room fresh_)=pendingPoints a past := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,held,_,_,trees,_⟩ := old.housed
  obtain ⟨_,_,ok⟩ := held.ranks.layout.ranks
  exact Controller.pending_add ok.state trees.1.1 new_ big room fresh_

open Slot.Primary.Grove.Cleanup (perPath)

theorem MarkedEditor.remove_point
    (old : MarkedEditor hs j s frame past a fee)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (p : Point) (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (allowed : Permitted a p big live n) :
    let b := (a.erase p big live).ret
    ∃u h fresh price time,
      remove.Runs s u time (s.size+time) ∧ u.heap=h ∪ frame ∧ h.Disjoint frame ∧
      MarkedEditor hs j u frame fresh b price ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project h) (u.extra (operand 105 1)) ∧
      (∀i,(fresh i).lines⊆(past i).lines) ∧
      time+cleanCredit N M n b price fresh≤
        cleanCredit N M n a fee past+(cleanBase hs N M j+perPath n) := by
  cases old with
  | initial => exact (Finset.notMem_empty _ live).elim
  | active stored warm =>
    obtain ⟨u,next,tail,d,g,B',src₀,w,fresh,run,heap,sep,done,layer_,ready,sub,bill⟩ :=
      stored.remove_point limit compareTime p big live arg warm allowed
    rw [←done.serving.root] at layer_
    exact ⟨u,next ∪ tail,fresh,_,w,run,heap,sep,.active done ready,layer_,sub,bill⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
