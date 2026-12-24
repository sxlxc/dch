module

public import DCH.Hull.ChartBucketRisePatchCascadePublishShown
import Mathlib.Tactic

/-! Recover a stable staged archive on the very heap the program left, with its source preserved outside all secondary images. -/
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
theorem archive
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (done : Filed c post P m b b' epoch fb x height nodeX v dst frame source u.heap page hasRoot)
    (tree_ : StoredTree c m own source epoch fb ids layout_ marks height nodeX)
    (state : Staged c P epoch x dst n v₀)
    (ok : Lit post P (mask (mask v.heap frame.keys) (images post b)) fb (n+1) v₀) :
    let cfg := reopen P v₀.1
    let heap := mask dst.heap frame.keys
    let out := Split.staged c epoch x
    Archive cfg heap b' out (frozen cfg b' heap) fb ∧ ∃w,Stream.Stable cfg heap b' out fb w ∧
      Held (Arena.project dst.heap) (b' (P.page v₀.1)).header 3 w := by
  let cfg := reopen P v₀.1
  let heap := mask dst.heap frame.keys
  let out := Split.staged c epoch x
  have witness := ok.show_tree start_ done tree_ state.cache
  obtain ⟨w,ready⟩ := witness.display
  have clean := Flat.closed (c:=P) done.stored.joint done.public_
  have safe : Flat.Closed cfg b' (mask heap (images P b')) := ⟨clean.allocated,clean.guarded,clean.shield⟩
  obtain ⟨route_,stable_⟩ := (ready.reopen_at v₀.1).directories safe rfl state.root_
  have route : Routing cfg heap b' out := by
    obtain ⟨r,dir,keep,off⟩ := route_.rows
    exact ⟨⟨r,dir,fun _ _ rd => NavigationSpliceRepack.projected (mask_keep _ _) _ _ (keep _ _ rd),off⟩,
      route_.active⟩
  have stable : Stream.Stable cfg heap b' out fb w := by
    obtain ⟨d,idx,keep,off⟩ := stable_.footprint
    exact ⟨d,idx,fun _ _ rd => mask_keep _ _ _ _ (keep _ _ rd),off⟩
  have book := book_after start_ done
  have old := start_.stage.old
  have fallback : fb.Valid P.tag := by
    rw [book.cont.tag,←start_.stage.g.tag]
    exact old.fallback
  have current := done.stored
  have endpoints := book.keys.mono (payload start_ done)
  refine ⟨⟨⟨route,current.joint,current.aligned,current.valid,current.distinct,current.bound⟩,old.dense,fallback,
    mask_keep _ _,?_,endpoints,fun i hi => witness.limits _ (state.covers i hi)⟩,
      w,stable,?_⟩
  · rw [frozen,mask_keys];exact Finset.sdiff_disjoint
  · rw [Display] at ready
    obtain ⟨side,rfl,dir⟩ := ready.2.1
    exact dir.edge.mono (fun _ _ rd => NavigationSpliceRepack.projected (mask_keep _ _) _ _
      (NavigationSpliceRepack.projected (mask_keep _ _) _ _ rd))

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
