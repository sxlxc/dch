module

public import DCH.Hull.ChartBucketRisePatchTicketExactAdd
import Mathlib.Tactic

/-! Cold or warm insertion at any hierarchy height reached by a stored editor. The public precondition refers only to the symbolic change list and its emitted split records. -/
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


open Rise.ChildEdit.Ancestor.InPlacePort (splitRecords accepts_iff actual_root)
open Rise (interim)
open Sentinels.Symbolic (Leaf endpoints)
variable {x : Leaf} {xs : List Leaf}

inductive Reusable (hs : Merger.Spec ops rep φ C) (j : ℕ) (s : Work 105) (frame : Rows 6) :
    State hs baseHeap j → ℕ → Prop where
  | initial (old : Cold s j) (eq : s.heap=frame) : Reusable hs j s frame (startState hs j) 0
  | active {a : State hs baseHeap j} {own rest : Rows 6} {c : Config} {f : Fleet} {A : ArchiveRows}
      {q : Rows 6} {fb : FallbackRow}
      (old : Stored a s own rest frame c f A q fb (BlockImage.satisfies (anyShape j)))
      (live : a.data.idx.tree.root≠.empty) :
      Reusable hs j s frame a (c.potential f a.data.idx)

theorem Editor.reusable (old : Editor hs j s frame a cap fee) : Reusable hs j s frame a fee := by
  cases old with
  | initial cold_ eq => exact .initial cold_ eq
  | active stored flat _ => exact .active stored (by rw [flat];simp)

theorem Reusable.argument (old : Reusable hs j s frame a fee) (p : Point) :
    Reusable hs j (nextRequest s p) frame a fee := by
  cases old with
  | initial cold_ eq =>
    exact ((Editor.initial cold_ eq).argument p).reusable
  | active stored live => exact .active (stored.relocate rfl (next_private ..)) live

private theorem add_test {n before after rate j : ℕ}
    (budget : n+after≤before+rate*(j+1)) :
    n+3+after≤before+(rate+3)*(j+1) := by rw [Nat.add_mul];omega

set_option maxRecDepth 4096 in
theorem Reusable.insert_point
    (old : Reusable hs j s frame a fee)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (p : Point) (big : 256≤j) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live)
    (arg : Argument s p)
    (none : a.data.idx.tree.root≠.empty →
      NoSplits (a.add p big room fresh).ret a.data.idx (emitAdd a p big room fresh).journal.ret) :
    let b := (a.add p big room fresh).ret
    ∃t h price time,
      insert.Runs s t time (s.size+time) ∧ t.heap=h ∪ frame ∧ h.Disjoint frame ∧
      Reusable hs j t frame b price ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project h) (t.extra (operand 105 1)) ∧
      time+credit N M b price≤credit N M a fee+(insertRate hs N M+3)*(j+1) := by
  cases old with
  | initial cold_ empty =>
    have space : 0+2*births (emitAdd (startState hs j) p big room fresh).journal.ret≤2*degree j := by
      rw [seed_journal]
      have bound : 1≤degree j := Nat.one_le_pow _ _ (by decide)
      exact Nat.mul_le_mul_left 2 bound
    obtain ⟨t,h,price,time,run,heap,dis,done,layer_,paid⟩ :=
      (Editor.initial (hs:=hs) cold_ empty).insert_point limit compareTime p big room fresh arg space
    exact ⟨t,h,price,time,run,heap,dis,done.reusable,layer_,paid⟩
  | active stored live =>
    obtain ⟨t,next,tail,d,g,B,q,n,run,heap,dis,done,layer_,ready,paid⟩ :=
      (stored.relocate (t:=zero s) rfl (zero_extra s)).add_exact limit compareTime p big room fresh
        (zero_arg arg) live (none live) (carries_any _ p big room fresh)
    have go := insert_runs (stored.check_live live) run
    rw [←done.serving.root] at layer_
    exact ⟨t,next ∪ tail,_,_,go,heap,dis,.active done ready,layer_,add_test paid⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
