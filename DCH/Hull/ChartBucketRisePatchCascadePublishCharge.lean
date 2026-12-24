module

public import DCH.Hull.ChartBucketRisePatchCascadePublishHistory
import Mathlib.Tactic

/-! Charge the exact history execution against the incoming potential and the original symbolic event weights. -/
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
open Perturb Filter BTree

theorem short
    (tree_ : StoredTree c m own source epoch fb ids layout_ marks height nodeX) :
    (Split.changed c epoch x).events.length≤keyTime c epoch x := by
  rw [events_eq _ _ tree_.ready.root_]
  exact (events_cost ..).trans (growth_time tree_.ready)

theorem charge
    (pub : Queued c P m b epoch x fb source frame own dst w)
    (tree_ : StoredTree c m own source epoch fb ids layout_ marks height nodeX)
    (large : 256≤c.exponent) {time : ℕ}
    (bill : Split.Log.estimate M P epoch x b b' time) :
    Rise.Charged M c P epoch x m b' (time+11) (36+37*keyTime c epoch x) := by
  have cont := pub.cont
  filter_upwards [bill,Split.projected_events large epoch x] with η cost project
  intro p sep
  obtain ⟨v,bl,sh⟩ := Rise.carry cont p
  have more : Split.Separated v := by unfold Split.Separated;rw [bl];exact sep
  have paid := cost v more
  have wt : Split.weight v=Split.weight p := by
    unfold Split.weight;rw [bl,sh,cont.exponent]
  have rate : Split.rate M P=Split.rate M c := by unfold Split.rate;rw [cont.exponent]
  dsimp only at paid ⊢
  rw [Rise.sameInserted cont,cont.exponent,cont.tag,sh,wt,rate,←project p] at paid
  rw [←project p]
  simp only [Split.realEvents,List.length_map] at paid ⊢
  have slits := short (x:=x) tree_
  have drop := pub.potential
  omega

theorem preserve_catalog
    (valid : BucketMemory.Valid baseHeap.toVerticalHeap c.point epoch.db)
    (labels : Catalog c source epoch fb) (events : List Sentinels.Symbolic.Event) :
    Catalog c source (Split.applyAll c epoch events) fb := by
  induction events generalizing epoch with
  | nil => exact labels
  | cons ev events ih =>
    obtain ⟨η,eq⟩ := (Sentinels.Symbolic.split_real baseHeap.toVerticalHeap c.point c.tag
      epoch.bounds epoch.db ev).2.exists
    let z := (BucketMemory.split baseHeap.toVerticalHeap c.point
      (Sentinels.Symbolic.realBounds c.tag η epoch.bounds) epoch.db (ev.real c.tag η)).ret
    have same := congrArg Cslib.Algorithms.Lean.TimeM.ret eq
    change z=(Split.result c epoch ev).db at same
    obtain ⟨state,home,_⟩ := BucketMemory.split_ok _ _
      (Sentinels.Symbolic.realBounds c.tag η epoch.bounds) _ valid (ev.real c.tag η)
    apply ih (epoch:=Split.result c epoch ev)
    · rw [←same];exact state
    · intro i live
      apply labels
      intro free
      rw [←same,show z.links.canonical.owner=_ from home] at live
      simp [BucketMemory.moveHome,free] at live

theorem Queued.installed
    (pub : Queued c P m b epoch x fb source frame own dst w) : Catalog P source (Split.inserted P epoch x) fb := by
  rw [←Split.inserted_eq]
  exact preserve_catalog pub.archive.index.valid pub.keys _

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
