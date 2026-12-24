module

public import DCH.Hull.ChartBucketRisePatchTicketSeedCredit
public import DCH.Hull.ChartEpochTicketSelect
import Mathlib.Tactic

/-! One insertion entry point tests the stored root and chooses initialization or warm editing. The same representation accepts new point arguments in the two input registers. -/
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


theorem Stored.relocate
    (old : Stored a s own rest frame c f A q fb keep)
    (heap : t.heap=s.heap) (extra : t.extra=s.extra) :
    Stored a t own rest frame c f A q fb keep := by
  refine ⟨heap.trans old.heap,old.dis,old.ext,⟨?_,?_,?_⟩,?_,?_,?_,old.archive,old.small,old.cut,old.saved,?_⟩
  · rw [extra];exact old.serving.active
  · rw [extra];exact old.serving.root
  · rw [extra];exact old.serving.index
  · rw [extra];exact old.housed
  · rw [extra];exact old.stop
  · rw [extra];exact old.degree_
  · rw [heap,extra];exact old.editor

theorem Stored.check_live
    (old : Stored a s own rest frame c f A q fb keep)
    (live : a.data.idx.tree.root≠.empty) :
    checkRoot.target (zero s)=some false := by
  obtain ⟨x,_,root,_⟩ := (old.endpoint live).edge
  have test : s.reg (Epoch.slot (operand 105 1))=.ptr x := old.serving.root.trans root
  simp [checkRoot,Comparison.target,zero,PointerMachine.Store.put,
    Function.update_of_ne (Epoch.slot_ne _ _),test]

def insert := Routine.seq (port 0) ((Assignment.clear (port (K:=width+105) 0)).routine 6)
  (Routine.branch checkRoot create add)

theorem insert_runs {value : Bool} (test : checkRoot.target (zero s)=some value)
    (exec : (if value then create else add).Runs (zero s) t n cap) :
    insert.Runs s t (n+3) (s.size+(n+3)) := by
  have clear : ((Assignment.clear (port 0)).routine 6).Runs s (zero s) 1 s.size :=
    Assignment.runs (a:=.clear (port 0)) (s:=s) rfl
  have run := Routine.branch_runs (P:=create) (Q:=add) test exec
  have bound : s.size≤cap := exec.input_size
  exact ((Routine.seq_runs (port 0) clear run).mono
    (by omega : 1+1+(n+1)≤n+3) (max_le bound (max_le bound le_rfl))).peak_by_time

inductive Editor (hs : Merger.Spec ops rep φ C) (j : ℕ) (s : Work 105) (frame : Rows 6) :
    State hs baseHeap j → ℕ → ℕ → Prop where
  | initial (old : Cold s j) (eq : s.heap=frame) : Editor hs j s frame (startState hs j) 0 0
  | active {a : State hs baseHeap j} {own rest : Rows 6} {c : Config} {f : Fleet} {A : ArchiveRows}
      {q : Rows 6} {fb : FallbackRow} {z : Parent} {bound : ℕ}
      (old : Stored a s own rest frame c f A q fb (BlockImage.satisfies (anyShape j)))
      (flat : a.data.idx.tree.root=.live 1 z) (arity : z.2.arity≤bound) :
      Editor hs j s frame a bound (c.potential f a.data.idx)

theorem Editor.argument (old : Editor hs j s frame a cap fee) (p : Point) :
    Editor hs j (nextRequest s p) frame a cap fee := by
  cases old with
  | initial cold eq =>
    refine .initial ⟨?_,?_⟩ eq <;> rw [next_private]
    · exact cold.level
    · exact cold.empty
  | active stored flat size => exact .active (stored.relocate rfl (next_private ..)) flat size

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
