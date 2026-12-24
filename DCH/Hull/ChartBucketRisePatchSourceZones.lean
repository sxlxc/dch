module

public import DCH.Hull.ChartBucketRisePatchPortRecords
import Mathlib.Tactic

/-! A disjoint extension of the input heap leaves all existing pages and terminals separate from the enlarged input. -/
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


namespace Ancestor
open Carry (Tip Tier Shelf Agree namedStore namedFocus Element)
open NavigationRepairFocus (prior following)
variable {height : ℕ} {parent : Tier (height+2)} {nodeX : Tier (height+1)}
    {page : ℕ→ℕ} {T L R : Layout}

variable {N M : ℕ} {rs : List Sentinels.Symbolic.Report} {ticket : Point→ℕ}
    {ids : Finset ℕ} {layout_ : ℕ→Layout} {marks : ℕ→ℕ}
    {before : Seek.Full} {extra : Fin 16→Word} {dst' : Up.Wide}
local notation "ξ" => NavigationRoute.port
open Perturb Filter

open NavigationSpliceRepack (hide)

variable {nextFrame : Rows 6}

theorem Zoning.enlarge (old : Zoning c m h source ids layout_ marks)
    (keep : Preserves h k)
    (fresh : ∀i∈q.keys,i∈h.keys → i∈source.keys) :
    Zoning c m k q ids layout_ marks := by
  refine ⟨old.active,?_,old.live.trans (Payload.kept keep),old.split,old.secondary,?_⟩
  · intro i mem
    have seen := old.mark i mem
    unfold Shield.marker at *
    cases rd : h.lookup (layout_ i).descriptor with
    | none => rw [rd] at seen;cases seen
    | some v => rw [keep _ _ rd,←rd];exact seen
  · exact Finset.disjoint_left.mpr fun _ inside hit =>
      Finset.disjoint_left.mp old.payload inside (fresh _ hit (old.live inside))

theorem Zoning.read (design : Zoning c m k q ids layout_ marks)
    (saved : Preserves q k) (mem : i∈ids) :
    Preserves q ((layout_ i).kept (c.page i) k) := by
  intro j v rd
  have free : j∉(layout_ i).mask (c.page i) := fun hit =>
    Finset.disjoint_right.mp design.payload (Finmap.mem_of_lookup_eq_some rd)
      (one_zone mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hit)))
  rw [Layout.outside _ _ _ free];exact saved _ _ rd

theorem Zoning.localRead (design : Zoning c m k q ids layout_ marks)
    (saved : Preserves q k) (mem : i∈ids) :
    Preserves q ((layout_ i).kept (c.page i) (mask k (outsideZones c layout_ marks ids i))) := by
  intro j v rd
  have free : j∉(layout_ i).mask (c.page i) := fun hit =>
    Finset.disjoint_right.mp design.payload (Finmap.mem_of_lookup_eq_some rd)
      (one_zone mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hit)))
  rw [Layout.outside _ _ _ free]
  exact design.source_ (zoneSet_mono (Finset.erase_subset _ _)) saved _ _ rd

theorem writable_source (old : Writable c m h source fb z a)
    (saved : Preserves q (a.kept (c.page z.1) h)) :
    Writable c m h q fb z a := by
  have tab := old.table
  exact ⟨old.active,old.reserved,⟨tab.resident,tab.spine,tab.head,tab.distinct,tab.measured,
    tab.ordinary,tab.history,tab.live,saved,tab.canonical,tab.alignment⟩,old.align⟩

theorem Layer.sourceChange (old : Layer c m k source epoch fb ids layout_ height nodeX)
    (design : Zoning c m k q ids layout_ marks)
    (saved : Preserves q k) :
    Layer c m k q epoch fb ids layout_ height nodeX := by
  induction height with
  | zero =>
    rw [Layer] at old ⊢
    exact ⟨old.1,old.2.1,writable_source old.2.2 (design.read saved old.1)⟩
  | succ n ih =>
    rw [Layer] at old ⊢
    have data := old.2.2.1
    exact ⟨old.1,old.2.1,⟨data.active,data.stored,data.ordinary,data.history,data.length,data.distinct,
      design.read saved old.1,data.young,data.canonical,data.children⟩,old.2.2.2.weaken (fun _ e => ih e)⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
