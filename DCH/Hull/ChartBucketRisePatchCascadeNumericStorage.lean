module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericParts
import Mathlib.Tactic

/-! Both child heaps and their image records survive numeric overflow. -/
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

open Patch (Shell Ports Mutation Foot Pin)
open HierarchySeekMachine.Headers (Managed)
open HierarchySeekMachine (frameRow)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept)
open Carry (location)
open scoped Classical

variable {f_ : Shell} {pin_ pin' : Ports} {A' R₀ : Finset ℕ} {stack : List Record}
    {ptr tail : Word} {base heap : Rows 4} {cursor : Word}
    {src_ : Item ℕ → Ports → ℕ → Prop} {slots : ℕ→ℕ} {elem : Item ℕ}

local notation "paths" => Seek.frames

variable {trash : List ℕ} {frame_ : Record}

open Carry (key growth grow fixPage cost)
variable {child_ : Tier (height+1)} {first : ℕ}

variable {changed_ remaining above : Finset ℕ}

open Merger.Physical.BridgeCode (set assign)
open HierarchySeekMachine (flagWord)
variable {n₀ : ℕ} {origin updated : Tier (n₀+1)} {finalTree : Tier (height+1)}

variable {final_ : Finset ℕ} {marker_ : ℕ}

variable {before mid afterW : Seek.Full} {extra : Fin 16→Word} {ids : Finset ℕ} {layout_ : ℕ→Layout}
local notation "ξ" => NavigationRoute.port
open Registry.Native (fresh fresh_free)

open NavigationPublishSplit (Published available)
open NavigationSpliceRepack (localized projectedCore hide projected no_alias)
open NavigationChildren (start)
open PageEditMachine (Ref)

variable {cut : Finset ℕ}

variable {N M : ℕ}

variable {stop dst' : Up.Wide}

variable {barrier slice : Finset ℕ}


namespace Cascade
variable {lhs rhs : Tier (height+1)} {de : ℕ}
open Carry (Args)
open NavigationOverflow (sequence newCells)
open NavigationRepairFocus (prior following)
local notation "Entries" => Sentinels.Symbolic.RecordKeys.Store ℕ


variable {st : Entries} {site_ : Carry.Focus} {low high : Element} {ls rs : List Cell}
  {cell : Cell} {depth : ℕ} {sl sr : Entries} {other_ desc hdr : ℕ} {ol nl or_ nr : List ℕ}
open Numeric (Duplex)

theorem image_kept (res : Contains h a p slot) (hit : i∈slot.image.rows) : i∈(a.kept p h).keys := by
  rw [Layout.kept,NavigationProtectedRefresh.cleared_keys]
  refine Finset.mem_sdiff.mpr ⟨res.base.state.live hit,?_⟩
  simp only [List.mem_toFinset,List.mem_cons,not_or]
  exact ⟨fun eq => res.base.resident_external (eq ▸ hit),
    fun eq => res.tip.external.2.2 (eq ▸ hit),fun eq => res.base.header_external (eq ▸ hit),
    res.external.2.2 _ hit⟩

variable (prep : Prepared c fb u p a slot A marker_ st site_ low high d de ls cell rs)
    (made : DividedParent c fb u v p a slot A st site_ low high d de ls cell rs sl sr j other_ desc hdr ol nl or_ nr)

include prep made
theorem DividedParent.contains :
    let left := rebuilt a a.descriptor a.header ol nl ((newCells ls cell rs d de j).take (degree c.exponent))
    let right := rebuilt a desc hdr or_ nr ((newCells ls cell rs d de j).drop (degree c.exponent))
    Contains v.heap left p slot ∧ Contains v.heap right other_ (Enrol.start hdr) := by
  have left := (made.parts prep).2.1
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
      exact off (Payload.kept left (image_kept prep.physical.contents cell)) (mask_iff.mpr (Or.inr hi))
  · apply addresses made.split_.right.resident made.split_.rightChildren
    · intro i hi
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hi
      have exterior := made.exterior _ (List.mem_map_of_mem (List.mem_of_mem_drop hm))
      rw [spare_keys] at exterior
      exact (Finset.mem_sdiff.mp exterior).1
    · exact fun i _ => Finset.notMem_empty _


theorem DividedParent.storage :
    let left := rebuilt a a.descriptor a.header ol nl ((newCells ls cell rs d de j).take (degree c.exponent))
    let right := rebuilt a desc hdr or_ nr ((newCells ls cell rs d de j).drop (degree c.exponent))
    Storage v.heap p slot left ∧ Storage v.heap other_ (Enrol.start hdr) right := by
  obtain ⟨lo,hi⟩ := made.contains prep
  exact ⟨⟨lo,made.split_.leftChildren,made.split_.left.head,prep.physical.header⟩,
    ⟨hi,made.split_.rightChildren,made.split_.right.head,rfl⟩⟩

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
