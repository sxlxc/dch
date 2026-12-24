module

public import DCH.Hull.ChartBucketRiseHalves
import Mathlib.Tactic

/-! The live secondary image and both routing arenas remain represented
when the spine cells are removed from each resident footprint. In
particular neither child may be packed over the other. -/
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


theorem addresses {r d a : ℕ} {image n}
    (pub : NavigationRepack.Resident h r d a image n ord nav) (sp : Spine h cs)
    (outside : ∀i∈cells cs,i∈(spare h r d a ord nav).keys)
    (free : ∀i∈cells cs,i∉image.rows) :
    NavigationRepack.Resident (externalHeap h cs) r d a image n ord nav := by
  apply NavigationSpliceRepack.restrict pub cs sp.chain
  intro i hi
  have mem := outside i hi
  rw [spare_keys] at mem
  have miss := (Finset.mem_sdiff.mp mem).2
  simp only [List.mem_toFinset,List.mem_append,List.mem_cons,not_or] at miss
  exact ⟨miss.1.1,miss.1.2.1,miss.1.2.2.1,miss.1.2.2.2,miss.2,free i hi⟩


variable (st : Stage c post epoch fb x z o a r u b source q)
    (made : Divided c post epoch fb x z o a r u v (b (c.page z.1)) A l k' j p d hd ord nav ord' nav')
include st made


theorem priv :
    let left := first a r epoch j (degree c.exponent) ord nav
    let right := second a r epoch j (degree c.exponent) d hd ord' nav'
    Private post b (c.page z.1) left ∧ ∀i∈post.area b,i∉right.mask p := by
  obtain ⟨apart,L,R⟩ := parts st made
  have notIn (i) (hi : i∈post.area b) (ne : i≠c.page z.1) (hd : i≠a.header) :
      i∈(a.kept (c.page z.1) u.heap).keys := by
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (st.old.index.joint.live hi)
    exact Finmap.mem_of_lookup_eq_some ((a.outside _ _ (st.safe _ hi ne hd)).trans rd)
  refine ⟨fun i hi ne h => off (Payload.kept L (notIn i hi ne h)),?_⟩
  intro i hi
  by_cases hit : i=c.page z.1
  · subst i;exact apart _ (List.mem_cons_self)
  by_cases hd_ : i=a.header
  · subst i;exact apart _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact off (Payload.kept R (notIn i hi hit hd_))

theorem contains :
    let left := first a r epoch j (degree c.exponent) ord nav
    let right := second a r epoch j (degree c.exponent) d hd ord' nav'
    Contains v.heap left (c.page z.1) (b (c.page z.1)) ∧ Contains v.heap right p (Enrol.start hd) := by
  have free := (priv st made).1
  have live := st.old.index.joint.allocated _ ((st.g.active _).mpr (Or.inr st.active))
  rw [st.g.address _ st.active] at live
  constructor
  · apply addresses made.split_.left.resident made.split_.leftChildren
    · intro i hi
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hi
      have exterior := made.exterior _ (List.mem_map_of_mem (List.mem_of_mem_take hm))
      rw [spare_keys,spare_keys] at exterior
      rw [spare_keys]
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp exterior).1).1,
        (Finset.mem_sdiff.mp exterior).2⟩
    · intro i hi cell
      have inside : i∈images post b := Finset.mem_biUnion.mpr ⟨_,live,cell⟩
      obtain ⟨ne,nd⟩ := images_off st.old.index.joint inside live
      rw [←st.header] at nd
      exact free _ (images_inside _ _ inside) ne nd (mask_iff.mpr (Or.inr hi))
  · apply addresses made.split_.right.resident made.split_.rightChildren
    · intro i hi
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hi
      have exterior := made.exterior _ (List.mem_map_of_mem (List.mem_of_mem_drop hm))
      rw [spare_keys] at exterior
      exact (Finset.mem_sdiff.mp exterior).1
    · exact fun i _ => Finset.notMem_empty _

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
