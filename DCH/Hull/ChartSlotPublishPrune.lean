module

public import DCH.Hull.ChartSlotPublishUnlink
public import DCH.Hull.ChartSlotPublishTrim
public import DCH.Hull.ChartLineDelete
import Mathlib.Tactic

/-! The smaller rank representation obtained from a completed erase. The directory still carries the old incidence links until the erase command is consumed. -/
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

variable {K : Rows 9} {mate' : ℕ → ℕ}

theorem WithLinks.prune {y : Tagged hs hp j}
    (ok : WithLinks c v d db ids s m w H mate r book g ln)
    (cut : r=some fb) (same : y.book=v.book) (num : t.reg 37=s.reg 37)
    (layout : Layout c y d db ids (desk t) k z K mate' (some fb))
    (old : s.heap=w ∪ (book ∪ frame))
    (dis : book.Disjoint frame) (eq : t.heap=z ∪ (book ∪ frame))
    (apart : z.Disjoint (book ∪ frame)) (pins : Owner.Pins y db g book k K d) :
    WithLinks c y d db ids t k z K mate' (some fb) book g ln := by
  obtain ⟨stored,read⟩ := Lines.project ok.stored old ok.off ok.cells.apart
  have keep := preserves_frame eq apart dis
  have parts := (Finmap.disjoint_union_right ..).mp apart
  have rank : Preserves z t.heap := by rw [eq];exact First.retain _ _
  have owners : Preserves book t.heap := by
    rw [eq]
    exact Writer.preserve (First.retain _ _) (First.recover apart)
  refine ⟨layout,ok.tag.trans (congrArg TicketBook.tag same.symm),?_,rank,?_,parts.1,pins,?_,?_,?_⟩
  · rw [same,num];exact ok.count
  · intro i hi active
    exact parts.2 i hi (IntervalTree.BucketMemory.Native.storage_live stored.registry active)
  · rw [same]
    refine ⟨owners,ok.cells.apart,?_⟩
    intro x hx
    obtain ⟨active,⟨row,rd,back⟩,origin⟩ := ok.cells.all_ x hx
    have hit : frame.lookup (Lines.name c v.book x)=some row :=
      (read _ (loc_mem _ active none)).trans rd
    exact ⟨active,⟨row,keep _ _ hit,back⟩,origin⟩
  · rw [same];exact restore_stored stored keep
  · rw [same,←cut];exact ok.names

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
