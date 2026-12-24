module

public import DCH.Hull.ChartEpochTicketImage
import Mathlib.Tactic

/-! The report queue borrows immutable cards and new records from the writer. Both halves of mutable pairs are excluded. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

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

variable {S : Scratch Y} {v : Roster.Image a} {addr : Address → ℕ} {td : TicketTree.Directory}

open BucketMemory.Native.Historical (Preserves)
variable {A : ArchiveRows} {w book : Rows 6} {xs : List ℕ} {H : Rows 9}
  {mate : ℕ→ℕ} {fb : FallbackRow}

def borrowed (A : ArchiveRows) (q : Rows 6) (fb : FallbackRow) : ArchiveRows :=
  ⟨q ∪ A.rows,some fb⟩

theorem Protected.borrow (old : Protected A h c f w book H mate td xs (some fb))
    (read : Preserves w h) (apart : w.Disjoint book)
    (away : Outside c h w book td xs) (remote : Remote c f w book td xs) :
    Protected (borrowed A (fixedRows H w mate) fb) h c f w book H mate td xs (some fb) := by
  refine ⟨fun _ eq => eq,?_,?_⟩
  · intro i row rd
    change (fixedRows H w mate ∪ A.rows).lookup i=some row at rd
    by_cases hit : i∈fixedRows H w mate
    · rw [Finmap.lookup_union_left hit] at rd
      exact read _ _ (Buckets.PairPage.mask_keep _ _ _ _ rd)
    rw [Finmap.lookup_union_right hit] at rd
    exact old.read _ _ rd
  · intro i hi
    rcases Finmap.mem_union.mp hi with fresh|kept
    · change i∈(fixedRows H w mate).keys at fresh
      rw [fixedRows,Buckets.PairPage.mask_keys] at fresh
      obtain ⟨mem,static⟩ := Finset.mem_sdiff.mp fresh
      obtain ⟨_,free,notLive⟩ := away.clean _ (.inl mem)
      exact ⟨remote _ (.inl mem),free,notLive,apart _ mem,fun _ => avoid_packed.mp static⟩
    · exact old.fixed _ kept


/-- A journal emitted by insertion has a representation in which the
entire command list can be read from protected rows alone. -/
structure Buffered (Y : Bank W) (a : State hs hp j) (idx : IndexState hp)
    (cs : List SCall) (m : Store K 6) (c : Config) (f : Fleet) (A : ArchiveRows)
    (keep : BlockImage j → Prop := fun _ => True) : Prop where
  original : Registered Y a idx cs m c f A keep
  data : ∃(B : ArchiveRows) (fb : FallbackRow), A.rows.keys ⊆ B.rows.keys ∧ B.fallback=some fb ∧
    (∀x,A.fallback=some x → fb=x) ∧ Registered Y a idx cs m c f B keep ∧
    ReadyQueue c B.rows fb (m.reg (Y.saved 19)) cs

theorem Buffered.forget {keep : BlockImage j → Prop} (ok : Buffered Y a idx cs m c f A keep) :
    Buffered Y a idx cs m c f A := by
  obtain ⟨B,fb,prior,cut,agree,reg,queue⟩ := ok.data
  exact ⟨ok.original.forget,B,fb,prior,cut,agree,reg.forget,queue⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
