module

public import DCH.Hull.ChartSlotPublishTrim
import Mathlib.Tactic

/-! A native bucket edit may change a resident and its incidence links. It preserves the rank pointers, descriptors and owner cells needed by the next call. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

open Buckets (Config)
variable {c : Config}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {k z : Rows 6} {p : Point} {v : Tagged hs hp j}
  {fb : IntervalTree.Sentinels.Symbolic.RecordKeys.Row}


open Buckets
open Buckets.Lines (Bench Code39)
open IntervalTree.BucketMemory.Native (storage loc_mem)
variable {book book' : Rows 6} {g f : Point → ℕ} {T : TicketBook}
  {r : Option FallbackRow} {s t : Bench} {b : Config} {ln : Lines.Links}


variable {td te : TicketTree.Directory} {xs ys : List ℕ} {P : ℕ}
  {u : Bench} {q : Point} {charge : ℕ}

open IntervalTree.BucketMemory.Native (Joint Transition)
variable {resident updated : Fleet} {db' : IntervalTree.BucketMemory.State V}

def Remote (c : Config) (f : Fleet) (w book : Rows 6) (td : TicketTree.Directory)
    (xs : List ℕ) :=
  ∀i,i∈w ∨ i∈book ∨ i∈td.area ∨ i∈xs → i∉c.area f

theorem WithLinks.refresh {e : IntervalTree.Registry.Native.Extra}
    (old : WithLinks c v d db ids s m w H mate r book g ln)
    (safe : Lines.Outside c s.heap w book td xs)
    (separate : Remote c resident w book td xs)
    (active : ∀i,i∈td.area ∨ i∈xs → i∈s.heap.keys)
    (regs : Retained s t)
    (step : Transition c.registry e c.pages c.page c.point s.heap t.heap resident updated db') :
    WithLinks {c with extra:=e} v d db ids t m w H mate r book g db'.links ∧
      Lines.Outside {c with extra:=e} t.heap w book td xs ∧ Remote {c with extra:=e} updated w book td xs ∧
      (∀i,i∈td.area ∨ i∈xs → t.heap.lookup i=s.heap.lookup i) := by
  have live (i) (hit : i∈w ∨ i∈book ∨ i∈td.area ∨ i∈xs) : i∈s.heap.keys := by
    rcases hit with mem|mem|ext
    · exact (safe.clean _ (.inl mem)).1
    · exact (safe.clean _ (.inr (.inl mem))).1
    · exact active i ext
  have same (i) (hit : i∈w ∨ i∈book ∨ i∈td.area ∨ i∈xs) :=
    step.frame.rows i (live i hit) (separate i hit)
  have rank : Preserves w t.heap := fun i u rd =>
    (same _ (.inl (Finmap.mem_of_lookup_eq_some rd))).trans (old.read i u rd)
  have owners : Preserves book t.heap := fun i u rd =>
    (same _ (.inr (.inl (Finmap.mem_of_lookup_eq_some rd)))).trans (old.cells.kept i u rd)
  refine ⟨⟨?_,old.tag,?_,rank,old.off,old.apart,old.old,⟨owners,old.cells.apart,?_⟩,
    ⟨step.joint.registry,step.joint.closed,old.stored.bound⟩,⟨old.names.decode,old.names.level,old.names.saved⟩⟩,⟨?_⟩,
    fun i hit => step.frame.free (live i hit) (separate i hit),fun i h => same _ (.inr (.inr h))⟩
  · exact old.layout.retag (fun _ _ => rfl) (fun _ h => ⟨h,rfl⟩)
      regs.same regs.top regs.bottom
  · rw [regs.number];exact old.count
  · intro q hq
    obtain ⟨on_,⟨row,read,word⟩,rev⟩ := old.cells.all_ q hq
    exact ⟨on_,⟨row,(step.descriptors _ on_).trans read,word⟩,rev⟩
  · intro l hl
    refine ⟨?_,(safe.clean l hl).2⟩
    rcases hl with mem|mem|mem
    · exact Lines.included rank mem
    · exact Lines.included owners mem
    · exact IntervalTree.BucketMemory.Native.storage_live step.joint.registry mem

theorem WithLinks.service (old : WithLinks c v d db ids s m w H mate r book g ln)
    (safe : Lines.Outside c s.heap w book td xs)
    (separate : Remote c resident w book td xs)
    (active : ∀i,i∈td.area ∨ i∈xs → i∈s.heap.keys)
    (regs : Retained s t)
    (step : Transition c.registry c.extra c.pages c.page c.point s.heap t.heap resident updated db') :
    WithLinks c v d db ids t m w H mate r book g db'.links ∧
      Lines.Outside c t.heap w book td xs ∧ Remote c updated w book td xs ∧
      (∀i,i∈td.area ∨ i∈xs → t.heap.lookup i=s.heap.lookup i) :=
  old.refresh safe separate active regs step

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
