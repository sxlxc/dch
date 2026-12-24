module

public import DCH.Hull.ChartLineAccumulate
import Mathlib.Tactic

/-! Separate the rank heap, the writable owner cells and the read-only descriptors after admission. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Lines
open PointerMachine HeapFrame IntervalTree Parametric Incidence
open IntervalTree.Registry.Native (Lane loc moreExtra fresh fresh_free register addKey)
open BucketMemory.Native (storage loc_mem)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {c b : Config} {h k m frame : Rows 6} {i r a : ℕ} {db : Links}
  {p : Point} {v : Record} {s t : Mem} {d : Book}

open Outer.Catalog (TicketBook)
variable {B : TicketBook}
open BucketMemory.Native.Historical (Preserves)
variable {book book' w : Rows 6} {g f : Point → ℕ} {q : Point}

theorem included (keep : Preserves w h) {l : ℕ} (hl : l∈w) : l∈h := by
  obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hl
  exact Finmap.mem_of_lookup_eq_some (keep _ _ rd)

theorem partition (ww : Preserves w k) (bb : Preserves book k) (dis : w.Disjoint book) :
    ∃frame,k=w ∪ (book ∪ frame) ∧ w.Disjoint (book ∪ frame) ∧ book.Disjoint frame := by
  have portion : Preserves (w ∪ book) k := by
    intro i u rd
    by_cases mem : i∈w
    · rw [Finmap.lookup_union_left mem] at rd;exact ww _ _ rd
    · rw [Finmap.lookup_union_right mem] at rd;exact bb _ _ rd
  obtain ⟨f,eq,away⟩ := First.extract portion
  have split_ := (Finmap.disjoint_union_left ..).mp away.symm
  rw [Finmap.union_comm_of_disjoint away,Finmap.union_assoc] at eq
  exact ⟨f,eq,(Finmap.disjoint_union_right ..).mpr ⟨dis,split_.1⟩,split_.2⟩

theorem project (old : Stored c h db B) (eq : h=w ∪ (book ∪ frame))
    (ranks : ∀l∈w,l∉storage c.registry) (cells : ∀l∈book,l∉storage c.registry) :
    Stored c frame db B ∧ ∀l∈storage c.registry,frame.lookup l=h.lookup l := by
  have read (l) (hl : l∈storage c.registry) : frame.lookup l=h.lookup l := by
    rw [eq,Finmap.lookup_union_right (show l∉w from fun mem => ranks _ mem hl),
      Finmap.lookup_union_right (show l∉book from fun mem => cells _ mem hl)]
  exact ⟨⟨old.registry.mono (fun j r hr => read _ (loc_mem _ hr _)),old.closed,old.bound⟩,read⟩

theorem Extension.apart (more : Extension h book book') (keep : Preserves w h)
    (dis : w.Disjoint book) : w.Disjoint book' :=
  fun i hi m => dis i hi (more.new_ i m (included keep hi))

end DCH.Primal.Physical.ChartIndex.Buckets.Lines
