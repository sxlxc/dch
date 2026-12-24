module

public import DCH.Hull.ChartBucketRisePatchFitZonePeers
import Mathlib.Tactic

/-! Build the full arbitrary-height edit precondition from a single page ownership invariant. -/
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

variable {r' : Splice} {B : Finset ℕ}

open Sentinels.Symbolic (nodes powers)
open SymbolicPath (Snapshot)
variable {tX : Tier n} {yT : Tier (height+1)}

variable {marks : ℕ→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store ℕ} {tag : Point→ℕ}
open NavigationSpliceRepack (hide)
open PageResidentMachine (item)

theorem branch_subset :
    branchZones c layout_ marks ids height nodeX⊆zoneSet c layout_ marks ids :=
  zoneSet_mono Finset.inter_subset_left

theorem zone_inside (mem : nodeX.1∈ids) :
    zone c layout_ marks nodeX.1⊆branchZones c layout_ marks ids height nodeX :=
  one_zone (Finset.mem_inter.mpr ⟨mem,List.mem_toFinset.mpr List.mem_cons_self⟩)

theorem branch_below {e : Sentinels.Symbolic.Item (Tier (height+1))}
    (mem : e∈parent.2.dir.items) :
    branchZones c layout_ marks ids height e.data ⊆ branchZones c layout_ marks ids (height+1) parent :=
  zoneSet_mono (Finset.inter_subset_inter (Finset.Subset.refl _)
    (fun _ hi => List.mem_toFinset.mpr (nodes_below mem _ (List.mem_toFinset.mp hi))))

theorem OwnedTree.separate
    (old : OwnedTree c m h source epoch fb ids layout_ marks 0 z)
    (design : Zoning c m h source ids layout_ marks)
    (_joint : Joint c.registry c.extra c.pages c.page c.point h epoch.db.links m)
    (apart : OffBranch c ids layout_ marks above 0 z) :
    Separate c h source fb z (layout_ z.1) above := by
  have layer := old.layout
  rw [Layer] at layer
  have tab := (writable_more old.stores (mask_subset (apart.sub layer.1) h)).table
  have off_ := Finset.disjoint_left.mp (apart.entry layer.1)
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (design.live (apart.covered hi))
    exact Finmap.mem_of_lookup_eq_some (((layout_ z.1).outside _ _
      (fun bad => off_ hi (Finset.mem_insert_of_mem (List.mem_toFinset.mpr bad)))).trans rd)
  · rw [←kept_mask];exact tab.alignment
  · rw [←kept_mask];exact tab.keys
  · intro i hi hit
    obtain rfl := Word.ptr.inj (Option.some.inj (hi.symm.trans (design.mark _ layer.1)))
    exact off_ hit (Finset.mem_insert_self ..)

theorem OwnedTree.lowerSafe
    (old : OwnedTree c m h source epoch fb ids layout_ marks (height+1) parent)
    (design : Zoning c m h source ids layout_ marks)
    (joint : Joint c.registry c.extra c.pages c.page c.point h epoch.db.links m)
    (apart : OffBranch c ids layout_ marks above (height+1) parent) (x : Leaf) :
    let selected := Carry.child c x (height+1) parent
    let lower := branchZones c layout_ marks ids height selected
    Ancestor.lowerSafe c fb h x height parent (zone c layout_ marks parent.1∪above∪lower) := by
  intro _ _ e hit
  obtain ⟨child,mem,rfl,dis⟩ := old.clean.peer hit
  have layer := old.layout
  rw [Layer] at layer
  have smaller_ := apart.child design old.clean.unique mem layer.1
  have free : Disjoint (branchZones c layout_ marks ids height (Carry.child c x (height+1) parent))
      (branchZones c layout_ marks ids height child.data) :=
    design.apart (fun _ hx hy => dis (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy))
  have child_ := (old.child mem).isolate (old.stored_child mem) design joint
    ⟨Finset.union_subset smaller_.covered branch_subset,Finset.disjoint_union_left.mpr ⟨smaller_.off,free⟩⟩
  unfold region
  rw [←mask_project]
  exact child_.bound.more (mask_keep _ _)

theorem OwnedTree.usable
    (old : OwnedTree c m h source epoch fb ids layout_ marks height nodeX)
    (design : Zoning c m h source ids layout_ marks)
    (joint : Joint c.registry c.extra c.pages c.page c.point h epoch.db.links m)
    (apart : OffBranch c ids layout_ marks above height nodeX) :
    Usable c m h source fb layout_ height nodeX (branchZones c layout_ marks ids height nodeX) above := by
  induction height generalizing above with
  | zero =>
    have layer := old.layout
    rw [Layer] at layer
    rw [Usable]
    exact ⟨old.separate design joint apart,fun _ hi => zone_inside layer.1 (Finset.mem_insert_of_mem hi)⟩
  | succ n ih =>
    have layer := old.layout
    have view_ := old.stores
    rw [Standing] at view_
    rw [Layer] at layer
    rw [Usable]
    have room := view_.1.mono (NavigationSpliceRepack.projected (mask_keep _ _))
    refine ⟨room,marks nodeX.1,design.mark _ layer.1,(apart.entry layer.1).symm,?_⟩
    intro x
    have chosen := (focus_item c x layer.2.2.2 []).1
    have cap := branch_below (c:=c) (layout_:=layout_) (marks:=marks) (ids:=ids) chosen
    have below := apart.child design old.clean.unique chosen layer.1
    refine ⟨_,Zones_child design old.clean.unique chosen layer.1,?_,Finset.union_subset cap ?_,
      old.lowerSafe design joint apart x,ih (old.child chosen) below⟩
    · intro i hi
      have member := joint.allocated _ layer.2.2.1.active
      exact Finset.disjoint_right.mp (design.secondary.mono_left branch_subset)
        (Finset.mem_biUnion.mpr ⟨_,member,hi⟩)
    · exact fun _ hit => zone_inside layer.1 (Finset.mem_insert_of_mem hit)

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
