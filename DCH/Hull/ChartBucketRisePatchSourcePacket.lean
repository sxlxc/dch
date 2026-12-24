module

public import DCH.Hull.ChartBucketRisePatchSourceAttach
import Mathlib.Tactic

/-! Extend the read-only input by a newly allocated packet, retaining all writable pages at their existing addresses. -/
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

theorem Endpoint.extend
    (old : Endpoint c m h frame epoch fb source w)
    (outside : Preserves nextFrame k)
    (keep : Preserves (mask h frame.keys) (mask k nextFrame.keys))
    (reads : Preserves q (mask k nextFrame.keys))
    (more : Preserves source q)
    (fresh : ∀i∈q.keys,i∈(mask h frame.keys).keys → i∈source.keys) :
    Endpoint c m k nextFrame epoch fb q w := by
  apply old.expandSource outside keep _ fresh (old.keys_.mono more)
  intro i v rd
  have off : i∉c.area m := by
    intro hit
    have mem := fresh i (Finmap.mem_of_lookup_eq_some rd) (old.archive.index.joint.live hit)
    exact Finset.disjoint_left.mp old.archive.apart (Payload.kept old.payload mem) hit
  rw [frozen,lookup_mask _ off]
  exact reads _ _ rd

theorem Endpoint.packet {records : List ℕ}
    (old : Endpoint c m h frame epoch fb source w)
    (outside : Preserves nextFrame k)
    (new_ : Payload.Temp (mask h frame.keys) source (mask k nextFrame.keys) q records) :
    Endpoint c m k nextFrame epoch fb q w := by
  apply old.extend outside new_.physical.base new_.reads new_.archive.base
  rw [new_.archive.keys]
  intro i mem hit
  exact (Finset.mem_union.mp mem).resolve_right (Finset.disjoint_left.mp new_.physical.fresh hit)

theorem Endpoint.append
    (old : Endpoint c m h frame epoch fb source w)
    (outside : Preserves nextFrame k)
    (keep : Preserves (mask h frame.keys) (mask k nextFrame.keys))
    (reads : Preserves q (mask k nextFrame.keys))
    (fresh : (mask h frame.keys).Disjoint q) :
    Endpoint c m k nextFrame epoch fb (source ∪ q) w := by
  apply old.extend outside keep _ (First.retain _ _)
  · rw [Finmap.keys_union]
    intro i mem hit
    exact (Finset.mem_union.mp mem).resolve_right (fresh _ hit)
  · intro i v rd
    by_cases hit : i∈source
    · rw [Finmap.lookup_union_left hit] at rd
      exact keep _ _ (mask_keep _ _ _ _ (old.payload _ _ rd))
    rw [Finmap.lookup_union_right hit] at rd
    exact reads _ _ rd

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
