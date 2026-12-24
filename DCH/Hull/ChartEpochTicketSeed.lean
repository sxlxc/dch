module

public import DCH.Hull.ChartEpochTicketCold
import Mathlib.Tactic

/-! The first insertion issues exactly one publication. Its plan and the disjointness of report handles follow from the empty initial index. -/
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
open Epoch.Group.Native
def singletonReport (p : Point) : Sentinels.Symbolic.Report :=
  ⟨[p],.bottom,.top,[⟨p,.bottom,.top⟩]⟩

theorem first_report (p : Point) (tag : Point→ℕ) (j : ℕ) :
    asCall (rankBudget j) tag ([],[p])=.publish [] [singletonReport p] := by
  have pos : 0<rankBudget j := Nat.add_pos_left (by decide) _
  have pack : packList (rankBudget j) [p]=[[p]] := by
    simp [packList,Chunks.push,Chunks.empty,Chunks.finish,show 1≠2*rankBudget j by omega]
  simp only [asCall,pack]
  rfl

set_option maxRecDepth 4096 in
theorem seed_journal (hs : Merger.Spec ops rep φ C) (p : Point) (big : 256≤j) (room fresh) :
    (emitAdd (startState hs j) p big room fresh).journal.ret=[.publish [] [singletonReport p]] := by
  let a := startState hs j
  have queue := queue_meaning a p big room fresh
  obtain ⟨_,choice,_⟩ := Slot.tagged_choice a p big room fresh
  dsimp only at queue choice
  have none_ : (a.data.frame.add p big room fresh).data.primary.births=[] := choice.births
  rw [←queue,none_,added,List.map_nil,List.map_cons,List.map_nil,first_report]

theorem Prepared.seed_legal (old : Prepared a emptyIndex [.publish [] [singletonReport p]] s h c f A)
    (source : ∀ᶠ η in PositiveLimit,Nonempty
      (PublicationEntry baseHeap.toVerticalHeap a.book.decode a.book.tag j emptyIndex [] [singletonReport p] η)) :
    Buckets.Stream.Legal c emptyIndex [] a.book.tag [singletonReport p] := by
  exact publication_legal old.registry source

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
