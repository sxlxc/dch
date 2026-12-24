module

public import DCH.Hull.ChartBucketRiseArchive
import Mathlib.Tactic

/-! Reconstruct the two editable child layouts after a physical split.
Their six-field ownership lists are disjoint, and every surviving row
of the old complement lies outside both lists. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open NavigationPublishSplit (footprint)
open Shield (More marker)
open NavigationCommit (higher)
open Merger.Physical.BridgeCode (Script Atom ops)
variable {k' : Side} {ord' nav' : List ℕ} {p hd hd' : ℕ}

open Enrol (Book Added Vacant expand)
variable {P : Config} {w' : Fin 6→Word} {book : Book} {s' t' : PairPage.Mem}

variable {P' : Config} {m' b' : Fleet} {src dst after_ : Split.Log.Mem}
    {id_ : Branch→ℕ} {node other : Branch} {pick : Branch→ℕ}

namespace ChildEdit
variable {names : Names} {g : ℕ} {a' : Layout}
open Incremental.ResidentBase (emptyImage)


def first (a : Layout) (r : Splice) (epoch : Epoch) (j g : ℕ) (ord nav : List ℕ) : Layout :=
  {updated a r epoch j ord nav with children:=(joined r j).take g}

def second (a : Layout) (r : Splice) (epoch : Epoch) (j g d hd : ℕ) (ord nav : List ℕ) : Layout :=
  {updated a r epoch j ord nav with descriptor:=d,header:=hd,children:=(joined r j).drop g}

def pages (a : Layout) (p : ℕ) := (p::a.descriptor::a.header::a.ordinary)++a.history

theorem mask_iff : i∈a.mask p ↔ i∈pages a p ∨ i∈cells a.children := by
  simp only [Layout.mask,pages,List.mem_cons,List.mem_append];tauto

theorem known (prep : Prepared c post epoch fb x z o a r u) (fresh : j∉u.heap.keys) :
    (cells (joined r j)).Nodup ∧
      ∀i∈(a.kept (c.page z.1) u.heap).keys,i∉cells (joined r j) := by
  have prior := prep.spine
  rw [prep.children] at prior
  have clean : j∉cells r.children := by
    intro mem
    obtain ⟨b,hit,rfl⟩ := List.mem_map.mp mem
    exact fresh (prior.chain.live hit)
  constructor
  · have nd := prior.unique
    simp only [joined,NavigationOverflow.newCells,Splice.children,cells,List.map_append,List.map_cons,
      List.nodup_append,List.nodup_cons,List.mem_append,List.mem_cons,not_or] at nd clean ⊢
    refine ⟨nd.1,⟨⟨Ne.symm clean.2.1,nd.2.1.1⟩,
      clean.2.2,nd.2.1.2⟩,?_⟩
    intro i hi t ht
    rcases ht with rfl|ht
    · exact nd.2.2 i hi _ (Or.inl rfl)
    rcases ht with rfl|ht
    · exact fun eq => clean.1 (eq ▸ hi)
    · exact nd.2.2 i hi _ (Or.inr ht)
  · intro i hi
    have ne : i≠j := fun eq => fresh (eq ▸ Payload.kept (a.subset _ _) hi)
    have away : i∉cells a.children := fun h => off hi (mask_iff.mpr (Or.inr h))
    rw [prep.children] at away
    simp only [joined,NavigationOverflow.newCells,Splice.children,cells,List.map_append,List.map_cons,
      List.mem_append,List.mem_cons,not_or] at away ⊢
    exact ⟨away.1,away.2.1,ne,away.2.2⟩

theorem pieces {cs : List Cell} (nd : (cells cs).Nodup) (g : ℕ) :
    ∀i∈cells (cs.take g),i∉cells (cs.drop g) := by
  have total : cells ((cs.take g)++(cs.drop g))=cells cs := by rw [List.take_append_drop]
  rw [←total,cells,List.map_append,List.nodup_append] at nd
  exact fun i hi hj => nd.2.2 i hi i hj rfl


variable (st : Stage c post epoch fb x z o a r u b source q)
    (made : Divided c post epoch fb x z o a r u v (b (c.page z.1)) A l k' j p d hd ord nav ord' nav')
include st made


theorem parts :
    let left := first a r epoch j (degree c.exponent) ord nav
    let right := second a r epoch j (degree c.exponent) d hd ord' nav'
    (∀i∈left.mask (c.page z.1),i∉right.mask p) ∧
      Preserves (a.kept (c.page z.1) u.heap) (left.kept (c.page z.1) v.heap) ∧
      Preserves (a.kept (c.page z.1) u.heap) (right.kept p v.heap) := by
  let L := first a r epoch j (degree c.exponent) ord nav
  let R := second a r epoch j (degree c.exponent) d hd ord' nav'
  have old := known st.prep made.fresh
  have away (i) (mem : i∈(spare (spare v.heap p d hd ord' nav') (c.page z.1) a.descriptor a.header ord nav).keys) :
      i∉pages L (c.page z.1) ∧ i∉pages R p := by
    rw [spare_keys,spare_keys] at mem
    exact ⟨fun h => (Finset.mem_sdiff.mp mem).2 (List.mem_toFinset.mpr h),
      fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp mem).1).2 (List.mem_toFinset.mpr h)⟩
  have lhs (i) (hi : i∈cells L.children) : i∈cells (joined r j) := by
    obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hi
    exact List.mem_map_of_mem (List.mem_of_mem_take mem)
  have rhs (i) (hi : i∈cells R.children) : i∈cells (joined r j) := by
    obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hi
    exact List.mem_map_of_mem (List.mem_of_mem_drop mem)
  refine ⟨?_,?_,?_⟩
  · intro i hi hj
    rcases mask_iff.mp hi with pg|cl <;> rcases mask_iff.mp hj with pg'|cl'
    · have mem := live made.twins.outside i pg
      rw [spare_keys] at mem
      exact (Finset.mem_sdiff.mp mem).2 (List.mem_toFinset.mpr pg')
    · exact (away _ (made.exterior _ (rhs _ cl'))).1 pg
    · exact (away _ (made.exterior _ (lhs _ cl))).2 pg'
    · exact pieces old.1 _ i cl cl'
  · intro i row rd
    have mem := Finmap.mem_of_lookup_eq_some rd
    have off : i∉L.mask (c.page z.1) := fun hit => (mask_iff.mp hit).elim
      (away _ (Payload.kept made.twins.keep mem)).1 (fun hi => old.2 _ mem (lhs _ hi))
    exact (L.outside _ _ off).trans (made.full _ _ rd)
  · intro i row rd
    have mem := Finmap.mem_of_lookup_eq_some rd
    have off : i∉R.mask p := fun hit => (mask_iff.mp hit).elim
      (away _ (Payload.kept made.twins.keep mem)).2 (fun hi => old.2 _ mem (rhs _ hi))
    exact (R.outside _ _ off).trans (made.full _ _ rd)

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
