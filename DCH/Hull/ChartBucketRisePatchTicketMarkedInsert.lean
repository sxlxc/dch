module

public import DCH.Hull.ChartBucketRisePatchTicketMarkedEditor
import Mathlib.Tactic

/-! Stamped insertions preserve the exact set of hidden points. No pairing or one-page hypothesis is used. Only the actual symbolic transaction is tested for splits. -/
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


open Slot.Primary.Grove.Cleanup (perPath)

private theorem stamp_price {time before after fee j : ℕ}
    (paid : time+after≤before+fee*(j+1)+15) :
    time+3+after≤before+(fee+18)*(j+1) := by rw [Nat.add_mul];omega

theorem not_archived (fresh : p∉a.data.live) (absent : p∉pendingPoints a past) :
    Fresh a past p :=
  fun i hi h => absent (pending_iff.mpr ⟨fresh,i,hi,h⟩)

theorem tracked_empty (a : State hs baseHeap j) :
    pendingPoints a (original a)=∅ :=
  Finset.card_eq_zero.mp ((pending_count (.start a)).trans (outstanding_original a))

set_option maxRecDepth 4096 in
theorem MarkedEditor.insert_point
    (old : MarkedEditor hs j s frame past a fee)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (n : ℕ) (p : Point) (big : 256≤j) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live)
    (arg : Argument s p) (absent : p∉pendingPoints a past)
    (none : a.data.idx.tree.root≠.empty →
      NoSplits (a.add p big room fresh).ret a.data.idx (emitAdd a p big room fresh).journal.ret) :
    let b := (a.add p big room fresh).ret
    ∃u h fresh₀ price time,
      insertMarked.Runs s u time (s.size+time) ∧ u.heap=h ∪ frame ∧ h.Disjoint frame ∧
      MarkedEditor hs j u frame fresh₀ b price ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project h) (u.extra (operand 105 1)) ∧
      pendingPoints b fresh₀=pendingPoints a past ∧
      time+cleanCredit N M n b price fresh₀≤
        cleanCredit N M n a fee past+(insertRate hs N M+18)*(j+1) := by
  cases old with
  | initial cold_ empty =>
    subst frame
    obtain ⟨t,next,tail,d,g,B,q,fb,w,run,heap,dis,done,layer_,pair,lower,paid⟩ :=
      create_marked hs cold_.zeroed p big (zero_arg arg) room fresh .current
    have go := insertMarked_runs cold_.check run
    rw [←done.serving.root] at layer_
    have bill := first_credit hs limit compareTime p big room fresh _ _ paid
    refine ⟨t,next ∪ tail,_,_,_,go,heap,dis,.active done ?_,layer_,
      (tracked_empty _).trans (tracked_empty _).symm,?_⟩
    · rw [pair];simp [Buckets.First.target]
    · simp only [cleanCredit,outstanding_original,Nat.zero_mul,Nat.add_zero]
      apply stamp_price
      omega
  | active stored live =>
    have here := not_archived fresh absent
    obtain ⟨t,next,tail,d,g,B,q,w,run,heap,dis,done,layer_,ready,paid⟩ :=
      (stored.relocate (t:=zero s) rfl (zero_extra s)).add_marked limit compareTime p big room fresh
        (zero_arg arg) live (none live) (.archived here)
    have go := insertMarked_runs (stored.check_live live) run
    have same := stored.pending_add here big room fresh
    rw [←done.serving.root] at layer_
    refine ⟨t,next ∪ tail,_,_,_,go,heap,dis,.active done ready,layer_,same,?_⟩
    dsimp only [cleanCredit]
    rw [←pending_count done.history,same,pending_count stored.history]
    have bill := stamp_price paid
    omega

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
