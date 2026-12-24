module

public import DCH.Hull.ChartBucketRisePatchCascadePublishParent
import Mathlib.Tactic

/-! Derive a reusable parent directory from a packed repair on the exact protected heap. -/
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


namespace Publish
open Sentinels.Symbolic (nodes powers self writeRoots publish)
open SymbolicPath (cache_map contexts well_map cluster cluster_middle)
variable {n : ℕ} {t : Tier n} {v₀ : Tier (n+1)}
  {G H : Tier n → Prop} {g₀ g₁ : ℕ→Sentinels.Symbolic.Site}
  {gr : Carry.Results n} {rows : List ℕ}
  {shelf : Sentinels.Symbolic.Store (Tier n)}

variable {batch : Sentinels.Symbolic.Batch n} {wr : List Sentinels.Symbolic.Site}
    {fresh_ addr : ℕ} {valid : List ℕ}

variable {hasRoot : Bool} {requested : List ℕ} {marks : ℕ→ℕ}

variable {st : Entries} {site_ : Carry.Focus} {low high : Element} {ls rs : List Cell}
  {cell : Cell} {depth : ℕ} {sl sr : Entries} {other_ desc hdr : ℕ} {ol nl or_ nr : List ℕ}
open Numeric (Duplex)

variable (prep : Prepared c fb u p a slot A marker_ st site_ low high d de ls cell rs)
    (live : A⊆u.heap.keys)

include prep
theorem bounds_after (keep : Preserves (a.kept p u.heap) k) :
    ∀e∈sequence site_ low high,Bounds id (Carry.slot (Arena.project (mask k A))) fb c.tag
      (Arena.project (mask k A)) e := by
  intro e hit
  have at_ {ys : List Element} {ds : List ℕ} (supplied : shieldWires u.heap fb c.tag a p A ds ys)
      (mem : e∈ys) : ∃d,Tip fb c.tag (Arena.project (masked a p u.heap A)) d e := by
    induction supplied with
    | nil => simp at mem
    | cons head _ ih =>
      rcases List.mem_cons.mp mem with rfl|hit
      · exact ⟨_,head⟩
      exact ih hit
  obtain ⟨_,tip⟩ := at_ prep.supplied hit
  exact Carry.to_slot (tip.2.mono (NavigationSpliceRepack.projected (hide keep _)))

theorem outside_footprint {j r : ℕ}
    (keep : Preserves (a.kept p u.heap) (L.kept r k)) (free : j∉A)
    (present : A⊆u.heap.keys) : Disjoint (envelope L r j) A := by
  apply Finset.disjoint_left.mpr
  intro i hi hit
  rcases Finset.mem_insert.mp hi with eq|mem
  · exact free (eq ▸ hit)
  exact Finset.disjoint_right.mp prep.free hit (Finset.mem_insert_of_mem (List.mem_toFinset.mpr
    (confine keep (List.mem_toFinset.mp mem) (present hit))))

include live
theorem packed_page {lo hi : ℕ}
    (made : PackedParent c fb u v p a slot A st site_ low high d de ls cell rs j ord nav side lo hi root)
    (mark : marker v.heap a.descriptor=marker u.heap a.descriptor)
    (read : Duplex v.heap fb c.tag p (layoutAfter a ls cell rs d de j ord nav) (Cascade.packed st site_ low high))
    (pins : Numeric.Pointers (Arena.project v.heap) (newCells ls cell rs d de j) (sequence site_ low high)) :
    ParentPage c.tag fb (mask v.heap A) p (layoutAfter a ls cell rs d de j ord nav)
      (Cascade.packed st site_ low high) := by
  have off : marker_∉A := Finset.disjoint_left.mp prep.free (Finset.mem_insert_self ..)
  refine parent_page (c:=c) read (mark.trans prep.marked) (outside_footprint prep made.keep off live)
    pins ?_ prep.measure.1 ?_ made.history (bounds_after prep made.kept)
  · rw [Cascade.packed,NavigationCanonical.pack_items,ite_eq_right]
    intro eq
    have sz := prep.measure.1
    rw [eq,List.length_nil] at sz
    omega
  · rw [prep.measure.1]
    exact made.ordinary

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
