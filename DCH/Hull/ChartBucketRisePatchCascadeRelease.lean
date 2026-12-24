module

public import DCH.Hull.ChartBucketRisePatchCascadeNamed
import Mathlib.Tactic

/-! Protected records may be carried across either parent repair. The sweep list and frame cursor remain available. -/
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
  {cell : Cell} {depth : ℕ}
variable {lo hi : ℕ} {sl sr : Entries} {other desc hdr : ℕ}

theorem Step.protected
    (ok : Prepared c fb u p a slot (protect trash above) marker_ st site_ low high d de ls cell rs)
    (done : Step c fb u v p a slot (protect trash above) st site_ low high d de ls cell rs)
    (i : ℕ) (mem : i∈protect trash above) (live : i∈u.heap.keys) :
    v.heap.lookup i=u.heap.lookup i := by
  have absent : i∉a.mask p := fun hit => Finset.disjoint_right.mp ok.free mem
    (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hit))
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp live
  exact (done.kept i r ((a.outside p u.heap absent).trans rd)).trans rd.symm

theorem Step.release
    (ok : Prepared c fb u p a slot (protect trash above) marker_ st site_ low high d de ls cell rs)
    (done : Step c fb u v p a slot (protect trash above) st site_ low high d de ls cell rs)
    (live : protect trash above⊆u.heap.keys)
    (pending : Suspended c u trash stack) :
    Suspended c v trash stack := by
  refine resume pending ?_ (fun i hi => done.saved i (by omega))
  intro i mem
  have hit := Finset.mem_union_left above (List.mem_toFinset.mpr mem)
  exact done.protected ok i hit (live hit)

theorem Step.reserve
    (ok : Prepared c fb u p a slot (protect trash above) marker_ st site_ low high d de ls cell rs)
    (done : Step c fb u v p a slot (protect trash above) st site_ low high d de ls cell rs)
    (alive : above⊆u.heap.keys) :
    above⊆v.heap.keys := by
  intro i mem
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (alive mem)
  exact Finmap.mem_of_lookup_eq_some ((done.protected ok i (Finset.mem_union_right _ mem) (alive mem)).trans rd)

theorem Step.retain {mark : ℕ}
    (ok : Prepared c fb u p a slot (protect trash above) marker_ st site_ low high d de ls cell rs)
    (done : Step c fb u v p a slot (protect trash above) st site_ low high d de ls cell rs)
    (anchor : AnchorLive u trash mark) (part : mark∈above) :
    AnchorLive v trash mark := by
  have held := anchor.held
  rw [clean,mask_keys,Finset.mem_sdiff] at held
  refine ⟨(done.saved 59 (by decide)).trans anchor.cursor,?_⟩
  rw [clean,mask_keys]
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp held.1
  exact Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some
    ((done.protected ok mark (Finset.mem_union_right _ part) held.1).trans rd),held.2⟩

def edited (changed_ : Finset ℕ) (a : Layout) (p : ℕ) := changed_∪(a.mask p).toFinset

theorem Step.keep
    (done : Step c fb u v p a slot A st site_ low high d de ls cell rs)
    (keep : Preserves (mask h changed_) (clean u.heap trash)) :
    Preserves (mask h (edited changed_ a p)) (clean v.heap trash) := by
  intro i row hit
  rw [mask_lookup] at hit
  split at hit
  · contradiction
  rename_i off
  obtain ⟨old,free⟩ := Finset.notMem_union.mp off
  have before := keep i row ((lookup_mask h old).trans hit)
  rw [clean,mask_lookup] at before
  split at before
  · contradiction
  rename_i notTrash
  rw [clean,lookup_mask _ notTrash]
  exact done.kept _ _ ((a.outside _ _ (fun mem => free (List.mem_toFinset.mpr mem))).trans before)

theorem after_clean (h : Rows 6) (trash : List ℕ) (above : Finset ℕ) :
    region h (protect trash above) = region (clean h trash) above := by
  rw [region,region,clean,mask_project,mask_union,protect]


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
