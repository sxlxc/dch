module

public import DCH.Hull.ChartBucketRiseContents
import Mathlib.Tactic

/-! Transport a page, both arenas, and its child spine independently of
the surrounding hierarchy. Only four words of the pointed-to marker
are needed when a neighboring page registers its owner. -/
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


structure Storage (h : Rows 6) (p : ℕ) (slot : ResidentFleet.Slot) (a : Layout) : Prop where
  contents : Contains h a p slot
  spine : Spine h a.children
  head : ∃row,h.lookup a.descriptor=some row ∧ row 4=NavigationChildren.start a.children
  header : a.header=slot.header

namespace Storage
variable (phys : Storage h p slot a)
include phys

theorem live : ∀i∈a.mask p,i∈h.keys := real phys.contents phys.spine phys.head

theorem save (keep : Preserves h k) : Storage k p slot a := by
  obtain ⟨v,rd,ptr⟩ := phys.head
  refine ⟨NavigationSpliceRepack.lift phys.contents (NavigationSpliceRepack.hide keep _),
    ⟨phys.spine.unique,phys.spine.chain.move ?_⟩,⟨v,keep _ _ rd,ptr⟩,phys.header⟩
  intro x hx
  obtain ⟨row,read⟩ := Finmap.mem_iff.mp (phys.spine.chain.live hx)
  exact (keep _ _ read).trans read.symm

theorem transport (same : ∀i∈a.mask p,k.lookup i=h.lookup i)
    (image : ∀i∈slot.image.rows,k.lookup i=h.lookup i)
    (tip : ∀i,marker h a.descriptor=some (.ptr i) →
      ∀v,(Arena.project (F:=4) h).lookup i=some v → (Arena.project k).lookup i=some v) :
    Storage k p slot a := by
  have old := phys.contents
  have page_ := same p List.mem_cons_self
  have header_ := same a.header (by simp [Layout.mask])
  have desc_ := same a.descriptor (by simp [Layout.mask])
  have atVault {i} (hi : k.lookup i=h.lookup i) : (vault a k).lookup i=(vault a h).lookup i := by
    simp only [vault,externalHeap,Arena.clearedRows_lookup,hi]
  have page := atVault page_
  have header := atVault header_
  have desc := atVault desc_
  obtain ⟨row,rd,ptr⟩ := phys.head
  refine ⟨⟨old.receipt.move ?_ ?_,NavigationRetirement.base_move old.base page header ?_,
    old.nav.move header ?_,old.external,?_⟩,⟨phys.spine.unique,phys.spine.chain.move ?_⟩,
    ⟨row,desc_.trans rd,ptr⟩,phys.header⟩
  · simp only [externalHeap,Arena.clearedRows_lookup,desc_]
  · intro i hi
    have eq := same i (by simp [Layout.mask,hi])
    simp only [externalHeap,Arena.clearedRows_lookup,eq]
  · exact fun i hi => atVault (image _ hi)
  · exact fun i hi => atVault (same _ (by simp [Layout.mask,hi]))
  · obtain ⟨row,rd,ptr⟩ := old.tip.field
    obtain ⟨v,i,read,branch,zero,entry⟩ := old.tip.descriptor
    have hit := (exposed (a:=a) (h:=h) read).2.2
    have preserve := tip i (by simp [Shield.marker,hit,branch])
    refine ⟨⟨row,page.trans rd,ptr⟩,⟨v,i,desc.trans read,branch,zero,?_⟩,old.tip.distinct,old.tip.external⟩
    rw [←NavigationSpliceRepack.projectedCore] at entry ⊢
    simp only [Arena.project_lookup,Arena.clearedRows_lookup,externalHeap] at entry ⊢
    simp only [Arena.project_lookup] at preserve
    split_ifs at entry ⊢ <;> first | contradiction | exact preserve _ entry
  · intro x hx
    exact same _ (mask_iff.mpr (Or.inr (List.mem_map_of_mem hx)))

theorem restrict (area : ∀i∈a.mask p,i∉A) (image : ∀i∈slot.image.rows,i∉A)
    (mark : ∀i,marker h a.descriptor=some (.ptr i) → i∉A) : Storage (mask h A) p slot a := by
  apply phys.transport (fun _ hi => lookup_mask _ (area _ hi)) (fun _ hi => lookup_mask _ (image _ hi))
  intro i hi v rd
  rw [Arena.project_lookup,lookup_mask _ (mark _ hi),←Arena.project_lookup]
  exact rd

end Storage

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
