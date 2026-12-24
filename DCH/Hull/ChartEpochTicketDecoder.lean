module

public import DCH.Hull.ChartEpochTicketCycle
public import DCH.Parametric.SymbolicPrefix
import Mathlib.Tactic

/-! Every allocated ticket has a unique decoded point, including deleted lines retained by resident images. -/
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

theorem decode_injective (old : Registered bank a idx cs ⟨s.extra,h⟩ c f A) :
    Set.InjOn a.book.decode ↑(Finset.range a.book.next) := by
  obtain ⟨v,addr,td,_,_,_,_,_,_,_,_,_,_,stored,_⟩ := old.queue
  let tickets (i : ℕ) := a.book.tag (td.coord i)
  have named (i) (hi : i∈td.ids) := a.book.named (stored.indexed.unique.named i hi)
  have unique : Set.InjOn tickets ↑td.ids := by
    intro i hi j hj eq
    apply stored.indexed.unique.unique i hi j hj
    exact (named i hi).2.symm.trans ((congrArg a.book.decode eq).trans (named j hj).2)
  have same : td.ids.image tickets=Finset.range a.book.next := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (named _ hl).1
    · rw [Finset.card_image_of_injOn unique,Finset.card_range,stored.book.model.count]
  have recover (i) (hi : i∈Finset.range a.book.next) : a.book.tag (a.book.decode i)=i := by
    rw [←same] at hi
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
    exact congrArg a.book.tag (named l hl).2
  intro i hi l hl eq
  exact (recover i hi).symm.trans ((congrArg a.book.tag eq).trans (recover l hl))

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
