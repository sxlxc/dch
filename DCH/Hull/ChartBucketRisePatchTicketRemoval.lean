module

public import DCH.Hull.ChartBucketRisePatchTicketVisible
import Mathlib.Tactic

/-! The same program handles hidden erasures, rank-zero erasures and visible erasures through the primary hierarchy. Both the split guard and the short hull condition are needed only on the third arm. -/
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


open Slot.Primary
open Grove (Archived ArchivedForest)
open Grove.Cleanup (time space Bill)
variable {past : Archived rep j} {big : 256≤j} {live : p∈a.data.live}


open Grove.Cleanup (perPath)

theorem Stored.history (old : Stored a s own rest frame c f A q fb (StoredMarks a past)) :
    Grove.Postponed a past := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,marked⟩ := old.housed
  exact marked.1.1.1

theorem base_mono_remove (hs : Merger.Spec ops rep φ C) (N M j : ℕ) :
    removeBudget hs N M j≤cleanBase hs N M j := by
  unfold removeBudget cleanBase
  rw [Nat.add_mul]
  omega

def Permitted (a : State hs baseHeap j) (p : Point) (big : 256≤j)
    (live : p∈a.data.live) (n : ℕ) :=
  Visible a p live → ¬Owner.rankZero a p live →
    Owner.Solo.Short a p live ∧
    (a.data.frame.epoch.head.blocks.get (Slot.target a p live)).weight≤n ∧
    NoSplits (a.erase p big live).ret a.data.idx (emitErase a p big live).journal.ret

set_option maxRecDepth 4096 in
theorem Stored.remove_point
    (old : Stored a s own rest frame c f A q fb (StoredMarks a past))
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (p : Point) (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (warm : a.data.idx.tree.root≠.empty) (allowed : Permitted a p big live n) :
    let b := (a.erase p big live).ret
    ∃u next tail d g B' src₀ time fresh,
      remove.Runs s u time (s.size+time) ∧
      u.heap=(next ∪ tail) ∪ frame ∧ (next ∪ tail).Disjoint frame ∧
      Stored b u next tail frame d g B' src₀ fb (StoredMarks b fresh) ∧
      Layer mutableBase j b.data.idx b.book.tag (Arena.project (next ∪ tail)) d.root ∧
      b.data.idx.tree.root≠.empty ∧
      (∀i,(fresh i).lines⊆(past i).lines) ∧
      time+cleanCredit N M n b (d.potential g b.data.idx) fresh≤
        cleanCredit N M n a (c.potential f a.data.idx) past+(cleanBase hs N M j+perPath n) := by
  have bound := base_mono_remove hs N M j
  by_cases seen : Visible a p live
  · by_cases low : Owner.rankZero a p live
    · obtain ⟨u,next,tail,d,g,B',src₀,w,run,heap,sep,done,layer_,ready,bill⟩ :=
        old.marked_bottom limit compareTime p big live arg warm low
      refine ⟨u,next,tail,d,g,B',src₀,w,_,run,heap,sep,done,layer_,ready,?_,?_⟩
      · intro i
        unfold Owner.retireArchive
        by_cases h : i=Slot.target a p live
        · subst i;rw [Function.update_self,Owner.bottom_empty a p big live low];exact Finset.empty_subset _
        rw [Function.update_of_ne h]
      have delta := Nat.mul_le_mul_right (perPath n) (leaf_count big old.history low)
      dsimp only [cleanCredit]
      omega
    obtain ⟨short,cap₀,none⟩ := allowed seen low
    obtain ⟨u,next,tail,d,g,B',src₀,w,new_,run,heap,sep,done,layer_,ready,sub,bill⟩ :=
      old.marked_high limit compareTime p big live arg warm seen low short cap₀ none
    exact ⟨u,next,tail,d,g,B',src₀,w,new_,run,heap,sep,done,layer_,ready,sub,(Nat.le_add_right ..).trans bill⟩
  obtain ⟨u,next,tail,d,g,B',src₀,w,run,heap,sep,done,layer_,ready,bill⟩ :=
    old.marked_hidden limit compareTime p big live arg warm seen
  refine ⟨u,next,tail,d,g,B',src₀,w,past,run,heap,sep,done,layer_,ready,fun _ => Finset.Subset.refl _,?_⟩
  dsimp only [cleanCredit]
  rw [outstanding_hidden big old.history p live,Nat.succ_mul]
  omega

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
