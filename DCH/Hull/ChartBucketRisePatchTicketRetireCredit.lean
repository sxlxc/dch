module

public import DCH.Hull.ChartBucketRisePatchTicketRetire
public import DCH.Hull.ChartEpochTicketDensity
import Mathlib.Tactic

/-! All erasures end with a clean index. The primary path and journal command driver use the same symbolic batch for their accounting. -/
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


theorem clean_erase (a : State hs baseHeap j) (p : Point) (big live) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    Clean b a.data.idx plan.journal.ret := by
  have last := (erase_exact a p big live).index
  unfold Journal.publish at last
  by_cases seen : Visible a p live
  · rw [Owner.visible_journal a p big live seen] at last
    dsimp only
    rw [Owner.visible_journal a p big live seen]
    exact ⟨.inr (final_dense _ _ _ last),trivial⟩
  · rw [hidden_journal a p big live seen] at last
    dsimp only
    rw [hidden_journal a p big live seen]
    exact ⟨.inr (final_dense _ _ _ last),trivial⟩

def retireBudget (hs : Merger.Spec ops rep φ C) (N M j : ℕ) :=
  scale N M*(Tagged.factor hs baseHeap.toVerticalHeap*((j+1)+(baseCost (j^4))^2))+
    extraRate M*(baseCost (j^4))^2+8

private theorem retire_pay {start stop pre post x y time clock fee k extra v w : ℕ}
    (paid : w+stop≤start+fee+(v+21)*clock+8)
    (step : fee+y≤x+extra)
    (bound : clock≤time)
    (cost : time+post≤pre+k) :
    w+(stop+(80075+(v+21))*post+y)≤
      start+(80075+(v+21))*pre+x+((80075+(v+21))*k+extra+8) := by
  generalize h : 80075+(v+21)=scale_ at *
  have one := Nat.mul_le_mul (show v+21≤scale_ by omega) bound
  have mul := Nat.mul_le_mul_left scale_ cost
  rw [Nat.mul_add,Nat.mul_add] at mul
  omega

theorem retire_charge (N M : ℕ) (a : State hs baseHeap j) (p : Point) (big live)
    (before after w : ℕ) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    let clock := (batch b a.data.idx plan.journal.ret).time
    w+after≤before+supplement M b a.data.idx plan.journal.ret+(rate N M+21)*clock+8 →
    w+credit N M b after≤credit N M a before+retireBudget hs N M j := by
  intro b plan clock paid
  have size := (erase_exact a p big live).price
  change plan.front+clock+1≤(a.erase p big live).time at size
  have bounded : clock≤(a.erase p big live).time := by omega
  exact retire_pay paid (extraCredit.erase a M p big live) bounded
    (a.erase_ok p big live base_mono).2.2

set_option maxRecDepth 4096 in
theorem Stored.retire_close
    (old : Stored a s own rest frame c f A q fb keep)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (p : Point) (big : 256≤j) (live : p∈a.data.live)
    (warm : a.data.idx.tree.root≠.empty)
    (none : NoSplits (a.erase p big live).ret a.data.idx (emitErase a p big live).journal.ret)
    (buf : Buffer (a.erase p big live).ret a.data.idx (emitErase a p big live).journal.ret
      t k c f A B own q fb more)
    (update : Admission c c f (own ∪ rest) k)
    (post : t.heap=k ∪ frame) (dis : k.Disjoint frame)
    (ports : ∀i,t.extra (operand 105 i)=s.extra (operand 105 i))
    (deg : t.extra (degreeLane 105)=s.extra (degreeLane 105)) :
    let b := (a.erase p big live).ret
    ∃u next tail d g B' time,
      finish.Runs t u time (t.size+time) ∧
      u.heap=(next ∪ tail) ∪ frame ∧ (next ∪ tail).Disjoint frame ∧
      Stored b u next tail frame d g B' (sourceRows B own q) fb more ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project (next ∪ tail)) d.root ∧
      b.data.idx.tree.root≠.empty ∧
      time+credit N M b (d.potential g b.data.idx)≤
        credit N M a (c.potential f a.data.idx)+retireBudget hs N M j := by
  let b := (a.erase p big live).ret
  let plan := emitErase a p big live
  obtain ⟨tail,_,entry⟩ := old.resume buf update (fun _ hi => ⟨hi,rfl⟩) ⟨rfl,fun _ => rfl,rfl⟩
    warm post dis (ports 1) (ports 2) deg
  have last : b.data.idx=(batch b a.data.idx plan.journal.ret).ret.data :=
    (erase_exact a p big live).index
  obtain ⟨u,next,d,g,B',w,run,out,apart,done,layer_,ready,_,paid⟩ :=
    entry.fit_from big (Receipts.erase a p big live) warm none
      (clean_erase a p big live) limit compareTime last
  exact ⟨u,next,tail,d,g,B',_,run,out,apart,done,layer_,ready,
    retire_charge N M a p big live _ _ _ paid⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
