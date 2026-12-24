module

public import DCH.Hull.ChartEpochTicketBegin
import Mathlib.Tactic

/-! The first registration materializes the fallback record used by all subsequent endpoint comparisons. -/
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
def startState (hs : Merger.Spec ops rep φ C) (j : ℕ) : State hs baseHeap j :=
  (Tagged.init hs baseHeap.toVerticalHeap j).ret

def initialRows (fb : Sentinels.Symbolic.RecordKeys.Row) : ArchiveRows := {fallback := some fb}

theorem fallback (image : Registered bank a idx cs ⟨s.extra,h⟩ c f) :
    ∃fb,Registered bank a idx cs ⟨s.extra,h⟩ c f (initialRows fb) ∧ fb.Valid c.tag := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,row,book,owner,tracked,lay,away,cells,
    remote,_,_,commands⟩ := image.queue
  refine ⟨row,⟨image.joint,image.align,image.valid,image.distinct,v,addr,td,dir,table,ids,x,w,
    H,mate,row,book,owner,tracked,lay,away,cells,remote,?_,trivial,commands⟩,(lay.names.saved _ rfl).2⟩
  refine ⟨fun _ eq => eq,?_,?_⟩
  · intro i r; simp [initialRows]
  · intro i hi; obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hi; simp [initialRows] at rd

abbrev emptyIndex := Sentinels.Symbolic.empty baseHeap.toVerticalHeap

theorem first_index (reg_ : Registered bank a emptyIndex cs ⟨s.extra,h⟩ c f A)
    (valid : fb.Valid c.tag) (pages : c.pages=∅) (root : c.root=.nil) :
    LocalIndex c h f emptyIndex .nil (initialRows fb) := by
  let base := Buckets.PairPage.mask h (h.keys \ c.area f)
  have same (i) (hi : i∈c.area f) : base.lookup i=h.lookup i := by
    unfold base
    rw [Buckets.PairPage.mask_lookup,ite_eq_right (fun hj => (Finset.mem_sdiff.mp hj).2 hi)]
  have none_ (i) (hi : c.active i) : False := by
    have at_ := reg_.joint.allocated i hi
    rw [pages] at at_
    exact Finset.notMem_empty _ at_
  have route : Buckets.Routing c base f emptyIndex := by
    refine ⟨⟨∅,root,?_,?_⟩,?_⟩
    · intro i v; simp
    · simp
    · intro i hi; exact (List.not_mem_nil hi).elim
  have archive : Archive c base f emptyIndex ∅ fb := by
    refine ⟨⟨route,reg_.joint.mono same,reg_.align,reg_.valid,reg_.distinct,
      fun i hi => (none_ i hi).elim⟩,?_,valid,?_,by simp,?_,fun i hi => (none_ i hi).elim⟩
    · intro i;exact Nat.lt_irrefl 0
    · intro i v;simp
    · intro i hi;exact (hi rfl).elim
  have stable : Buckets.Stream.Stable c base f emptyIndex fb .nil := by
    refine ⟨∅,⟨rfl,?_⟩,?_,by simp⟩
    · intro i hi;exact (List.not_mem_nil hi).elim
    · intro i v; simp
  refine ⟨base,∅,fb,archive,stable,Buckets.PairPage.mask_keep _ _,?_,rfl⟩
  simp only [base,Buckets.PairPage.mask_keys,Finset.subset_iff,Finset.mem_sdiff]
  tauto

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
