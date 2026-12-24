module

public import DCH.Hull.ChartSlotOwnerPinSoloFrame
import Mathlib.Tactic

/-! Retain the entire resident index, archived rows and all caller registers outside the singleton controller bank. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {scope : Option (Finset ℕ)}

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


variable {cmd : SCall} {cs : List SCall} {links : Buckets.Lines.Links}
  {G : Driver K} {Y : Bank W} {idx : IndexState hp}

open Buckets (Fleet)
open IntervalTree.BucketMemory.Native (Joint Aligned Transition roomPeak roomCost)
open IntervalTree.BucketMemory (Valid Distinct)
variable {c : Config} {i l : ℕ} {f g : Fleet} {k : Rows 6} {r : Driver.Row}

open Buckets.Lines (Restored SeparateAt Returned Intact)
open BucketMemory.Native.Historical (Preserves)
variable {td : TicketTree.Directory} {xs : List ℕ}
  {w book z newBook outer inner : Rows 6}
  {H M : Rows 9} {mate next : ℕ→ℕ} {fb : Option FallbackRow} {A : ArchiveRows}

theorem Repointed.residents (mod_ : Repointed h k w book z newBook)
    (prior : Residents c f idx h w book td xs) :
    Residents c f idx k z newBook td xs ∧ (∀i∈c.area f,k.lookup i=h.lookup i) := by
  have stable (i) (hi : i∈c.area f) :=
    mod_.survives _ (prior.joint.live hi)
      ⟨fun m => prior.away _ (.inl m) hi,fun m => prior.away _ (.inr (.inl m)) hi⟩
  have read (i) (hi : i∈c.area f) := (stable _ hi).2
  refine ⟨⟨prior.joint.mono read,prior.align,prior.valid,prior.distinct,?_⟩,read⟩
  intro i hi hit
  rcases hi with hz|hn|off
  · exact (stable _ hit).1.1 hz
  · exact (stable _ hit).1.2 hn
  · exact prior.away _ (.inr (.inr off)) hit

theorem Repointed.archive (mod_ : Repointed outer after w book z newBook)
    (old : Protected A outer c f w book H mate td xs fb)
    (eq : h=outer ∪ frame) (dis : outer.Disjoint frame)
    (before : h=w ∪ (book ∪ inner)) (after_ : k=z ∪ (newBook ∪ inner))
    (post : k=after ∪ frame) (spare : Spared H w mate M z next) :
    Protected A after c f z newBook M next td xs fb := by
  have keep (i) (hi : i∈A.rows) :
      after.lookup i=outer.lookup i ∧ (i∈z → Slot.Primary.Outside M next i) := by
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hi
    have live := Finmap.mem_of_lookup_eq_some (old.read _ _ rd)
    by_cases inside : i∈w
    · obtain ⟨kept,out⟩ := spare.spare i inside ((old.fixed i hi).2.2.2.2 inside)
      obtain ⟨row,hit⟩ := Finmap.mem_iff.mp inside
      have same : h.lookup i=outer.lookup i := by rw [eq,Finmap.lookup_union_left live]
      have saved : k.lookup i=after.lookup i := by
        rw [post,Finmap.lookup_union_left_of_not_in (dis _ live)]
      rw [←saved,←same,after_,before,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some (kept.trans hit)),
        Finmap.lookup_union_left inside]
      exact ⟨kept,fun _ => out⟩
    obtain ⟨off,read⟩ := mod_.survives i live ⟨inside,(old.fixed i hi).2.2.2.1⟩
    exact ⟨read,fun h => (off.1 h).elim⟩
  refine ⟨old.cut,fun i row rd =>
    (keep i (Finmap.mem_of_lookup_eq_some rd)).1.trans (old.read _ _ rd),?_⟩
  intro i hi
  obtain ⟨away,off,free,apart,_⟩ := old.fixed i hi
  exact ⟨away,off,free,by change i∉newBook.keys;rw [mod_.keys];exact apart,(keep _ hi).2⟩

namespace Bank

def solo (Y : Bank W) := Y.branchWith Owner.Solo.complete

end Bank

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
