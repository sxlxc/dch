module

public import DCH.Hull.ChartEpochTicketSurvive
import Mathlib.Tactic

/-! Immutable endpoint rows may share the primary allocation list. They remain outside the mutable packed records across a ticket edit, rank retirement and a resident transaction. -/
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
variable {te : TicketTree.Directory} {xs ys : List ℕ} {w book z : Rows 6}
  {H M : Rows 9} {mate next : ℕ→ℕ} {fb : Option FallbackRow}

structure ArchiveRows where
  rows : Rows 6 := ∅
  fallback : Option FallbackRow := none

structure Protected (d : ArchiveRows) (h : Rows 6) (c : Config) (f : Fleet) (w book : Rows 6)
    (H : Rows 9) (mate : ℕ→ℕ) (td : TicketTree.Directory) (xs : List ℕ)
    (fb : Option FallbackRow) : Prop where
  cut : ∀b,d.fallback=some b → fb=some b
  read : Preserves d.rows h
  fixed : ∀i∈d.rows,i∉c.area f ∧ i∉td.area ∧ i∉xs ∧ i∉book ∧ (i∈w → Slot.Primary.Outside H mate i)

variable {d : ArchiveRows}

theorem Protected.blank : Protected {} h c f w book H mate td xs fb := by
  constructor
  · simp
  · intro i row; simp
  · intro i hi; obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hi; simp at rd

theorem Protected.uptake (old : Protected d h c f w book H mate td xs fb)
    (ext : Epoch.Registry.Uptake h k xs ys td te) :
    Protected d k c f w book H mate te ys fb := by
  have stable (i) (hi : i∈d.rows) : k.lookup i=h.lookup i ∧ i∉te.area ∧ i∉ys := by
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hi
    obtain ⟨_,a,b,_⟩ := old.fixed i hi
    exact ext.outside i (Finmap.mem_of_lookup_eq_some (old.read _ _ rd)) a b
  refine ⟨old.cut,?_,?_⟩
  · intro i row rd
    exact (stable i (Finmap.mem_of_lookup_eq_some rd)).1.trans (old.read _ _ rd)
  · intro i hi
    exact ⟨(old.fixed i hi).1,(stable i hi).2.1,(stable i hi).2.2,(old.fixed i hi).2.2.2⟩

theorem Protected.change {db : BucketMemory.State V} {e : IntervalTree.Registry.Native.Extra}
    (old : Protected d h c f w book H mate td xs fb)
    (step : Transition c.registry e c.pages c.page c.point h k f g db) :
    Protected d k (Buckets.Batch.atExtra c e) g w book H mate td xs fb := by
  refine ⟨old.cut,?_,?_⟩
  · intro i row rd
    have read := old.read i row rd
    exact (step.frame.rows i (Finmap.mem_of_lookup_eq_some read)
      (old.fixed _ (Finmap.mem_of_lookup_eq_some rd)).1).trans read
  · intro i hi
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hi
    exact ⟨step.frame.free (Finmap.mem_of_lookup_eq_some (old.read _ _ rd))
      (old.fixed _ hi).1,(old.fixed _ hi).2⟩

theorem Protected.retire {inner_ full_ end_ : Rows 6}
    (old : Protected d h c f w book H mate td xs fb)
    (entry : full_=h ∪ frame) (dis : h.Disjoint frame)
    (before : full_=w ∪ (book ∪ inner_)) (after_ : end_=z ∪ (book ∪ inner_))
    (apart : z.Disjoint (book ∪ inner_)) (post : end_=k ∪ frame)
    (spare : Spared H w mate M z next) :
    Protected d k c f z book M next td xs fb := by
  have keep (i) (hi : i∈d.rows) :
      k.lookup i=h.lookup i ∧ (i∈z → Slot.Primary.Outside M next i) := by
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hi
    have live := Finmap.mem_of_lookup_eq_some (old.read _ _ rd)
    have eq : end_.lookup i=k.lookup i := by
      rw [post,Finmap.lookup_union_left_of_not_in (dis _ live)]
    have same : full_.lookup i=h.lookup i := by rw [entry,Finmap.lookup_union_left live]
    rw [←eq,←same]
    by_cases inside : i∈w
    · obtain ⟨kept,out⟩ := spare.spare i inside ((old.fixed i hi).2.2.2.2 inside)
      obtain ⟨row,hit⟩ := Finmap.mem_iff.mp inside
      rw [after_,before,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some (kept.trans hit)),
        Finmap.lookup_union_left inside]
      exact ⟨kept,fun _ => out⟩
    · have mem : i∈full_ := by rw [entry];exact Finmap.mem_union.mpr (.inl live)
      rw [before,Finmap.mem_union] at mem
      have outside : i∉z := fun hz => apart _ hz (mem.resolve_left inside)
      rw [after_,before,Finmap.lookup_union_right outside,Finmap.lookup_union_right inside]
      exact ⟨rfl,fun hz => (outside hz).elim⟩
  refine ⟨old.cut,fun i row rd =>
    (keep i (Finmap.mem_of_lookup_eq_some rd)).1.trans (old.read _ _ rd),?_⟩
  intro i hi
  obtain ⟨away,off,free,apart,_⟩ := old.fixed i hi
  exact ⟨away,off,free,apart,(keep _ hi).2⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
