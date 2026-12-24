module

public import DCH.Hull.ChartEpochTicketStampPostpone
public import DCH.Hull.ChartEpochTicketPrune
import Mathlib.Tactic

/-! Charge the whole flagged retirement, preserving the rooted secondary index. -/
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

variable {past : Slot.Primary.Grove.Archived rep j}

private theorem postponed_payment {before after pre post x y w price rate clock add scale fee : ℕ}
    (base : w+after≤before+price) (tagged : clock+post≤pre+rate)
    (extra : fee+y≤x+add) :
    w+(after+scale*post+y)≤before+scale*pre+x+(price+scale*rate+add) := by
  have mul := Nat.mul_le_mul_left scale ((Nat.le_add_left post clock).trans tagged)
  rw [Nat.mul_add] at mul
  omega


set_option maxRecDepth 4096 in
theorem Stamped.postpone_paid (rates : Rates) (old : Stamped a s h c f A past)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (hidden : ¬Visible a p live) (paired : PairedRoot a.data.idx) :
    let b := (a.erase p big live).ret
    ∃t k g n,(cleanErase Owner.hidden).Runs s t n
        (c.space h f+1+reserve j+frame.keys.card) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Stamped b t k c g A past ∧ PairedRoot b.data.idx ∧
      c.space k g≤c.space h f+1 ∧
      n+rates.fullCredit b (c.potential g b.data.idx)≤
        rates.fullCredit a (c.potential f a.data.idx)+rates.pruneBudget hs j := by
  obtain ⟨t,k,g,n,run,heap,sep,new,_,_,size,paid⟩ :=
    old.postpone eq dis p big live arg hidden
  have orig := old.serving.room eq
  refine ⟨t,k,g,n,run.mono le_rfl (by omega),heap,sep,new,paired.hidden p big live hidden,size,
    postponed_payment (scale:=rates.scale) (price:=removePrice j) ?_
      (a.erase_ok p big live base_mono).2.2 (extraCredit.erase a rates.comparison p big live)⟩
  unfold removePrice
  omega

end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
