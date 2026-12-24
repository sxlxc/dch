module

public import DCH.Hull.ChartSlotOwnerPinSoloRegistered
public import DCH.Hull.ChartEpochTicketRoute
import Mathlib.Tactic

/-! A frame theorem for a positive deletion whose owner table is modified precisely at the published incidences. -/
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

/-- An update to the origin table can change its contents while keeping its domain.
Every unrelated row in an enclosing frame is retained exactly. -/
structure Repointed (h k w book z newBook : Rows 6) : Prop where
  keys : newBook.keys=book.keys
  survives : ∀i∈h.keys,SeparateAt w book i → SeparateAt z newBook i ∧ k.lookup i=h.lookup i

theorem Repointed.of_split (old : h=w ∪ (book ∪ inner)) (post : k=z ∪ (newBook ∪ inner))
    (apart : z.Disjoint (newBook ∪ inner)) (keys : newBook.keys=book.keys) :
    Repointed h k w book z newBook := by
  refine ⟨keys,?_⟩
  intro i hi off
  have live : i∈inner := by
    rw [old,Finmap.keys_union,Finmap.keys_union] at hi
    exact (Finset.mem_union.mp ((Finset.mem_union.mp hi).resolve_left off.1)).resolve_left off.2
  have fresh : i∉newBook := by change i∉newBook.keys;rw [keys];exact off.2
  have free : i∉z := fun m => apart _ m (Finmap.mem_union.mpr (.inr live))
  refine ⟨⟨free,fresh⟩,?_⟩
  rw [post,old,Finmap.lookup_union_right free,Finmap.lookup_union_right off.1,
    Finmap.lookup_union_right fresh,Finmap.lookup_union_right off.2]

theorem Repointed.restore (mod_ : Repointed h k w book z newBook)
    {T : TicketBook} {name : Point → ℕ}
    (safe : Outside c outer w book td xs) (eq : h=outer ∪ frame) (dis : outer.Disjoint frame)
    (area : ∀l,l∈td.area ∨ l∈xs → l∈outer) (hit : i∈td.ids) (contacts : Contacts T h name td) :
    ∃after,Restored c after k frame z newBook td xs ∧ Contacts T after name td ∧
      Intact outer after td xs := by
  have same (l) (mem : l∈td.area ∨ l∈xs) : k.lookup l=h.lookup l := by
    have live : l∈h.keys := by rw [eq,Finmap.keys_union];exact Finset.mem_union_left _ (area l mem)
    exact (mod_.survives l live (safe.away mem).1).2
  have never : Returned h k w book z newBook i := by
    refine ⟨fun l hl off => (mod_.survives l hl off).1,fun l hl off _ => (mod_.survives l hl off).2,?_⟩
    exact fun v rd => ⟨v,(same i (.inl (Finset.mem_union_left _ hit))).trans rd,fun _ _ => rfl⟩
  obtain ⟨after,cut⟩ := never.restore (b:=c) safe eq dis area hit (fun _ _ => id)
  have retained (l) (mem : l∈td.area ∨ l∈xs) : after.lookup l=outer.lookup l := by
    have kept := same l mem
    rw [cut.split,Finmap.union_comm_of_disjoint cut.apart,
      Finmap.lookup_union_right (dis _ (area l mem)),eq,Finmap.lookup_union_left (area l mem)] at kept
    exact kept
  refine ⟨after,cut,contacts.transfer (fun l hl =>
    (cut.tickets l hl).trans (same l (.inl (Finset.mem_union_left _ hl)))),?_,
    fun l hl => retained l (.inr hl)⟩
  intro l hl
  rw [Arena.project_lookup,Arena.project_lookup,retained l (.inl hl)]

theorem Repointed.trim (mod_ : Repointed h k w book z newBook)
    (eq : h=outer ∪ frame) (dis : outer.Disjoint frame) (post : k=after ∪ frame) :
    Repointed outer after w book z newBook := by
  refine ⟨mod_.keys,?_⟩
  intro i hi off
  have live : i∈h.keys := by rw [eq,Finmap.keys_union];exact Finset.mem_union_left _ hi
  obtain ⟨outside,lookup⟩ := mod_.survives i live off
  rw [post,Finmap.lookup_union_left_of_not_in (dis i hi),eq,Finmap.lookup_union_left hi] at lookup
  exact ⟨outside,lookup⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
