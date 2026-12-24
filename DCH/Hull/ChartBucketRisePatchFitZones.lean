module

public import DCH.Hull.ChartBucketRisePatchFitPin
import Mathlib.Tactic

/-! Internal pages own pairwise disjoint cells. A child subtree may also read the common endpoint source and its secondary images. -/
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

def zone (c : Config) (layout_ : ℕ→Layout) (marks : ℕ→ℕ) (i : ℕ) :=
  envelope (layout_ i) (c.page i) (marks i)

def zoneSet (c : Config) (layout_ : ℕ→Layout) (marks : ℕ→ℕ) (ids : Finset ℕ) :=
  ids.biUnion (zone c layout_ marks)

def outsideZones (c : Config) (layout_ : ℕ→Layout) (marks : ℕ→ℕ) (ids : Finset ℕ) (i : ℕ) :=
  zoneSet c layout_ marks (ids.erase i)

def branchZones (c : Config) (layout_ : ℕ→Layout) (marks : ℕ→ℕ) (ids : Finset ℕ)
    (n : ℕ) (t : Tier (n+1)) :=
  zoneSet c layout_ marks (ids ∩ (nodes (n+1) t).toFinset)

structure Zoning (c : Config) (m : Fleet) (h source : Rows 6)
    (ids : Finset ℕ) (layout_ : ℕ→Layout) (marks : ℕ→ℕ) : Prop where
  active : ∀i∈ids,c.active i
  mark : ∀i∈ids,marker h (layout_ i).descriptor=some (.ptr (marks i))
  live : zoneSet c layout_ marks ids ⊆ h.keys
  split : ∀i∈ids,∀j∈ids,i≠j → Disjoint (zone c layout_ marks i) (zone c layout_ marks j)
  secondary : Disjoint (zoneSet c layout_ marks ids) (images c m)
  payload : Disjoint (zoneSet c layout_ marks ids) source.keys

structure OffBranch (c : Config) (ids : Finset ℕ) (layout_ : ℕ→Layout) (marks : ℕ→ℕ)
    (A : Finset ℕ) (n : ℕ) (t : Tier (n+1)) : Prop where
  covered : A ⊆ zoneSet c layout_ marks ids
  off : Disjoint A (branchZones c layout_ marks ids n t)

theorem zoneSet_mono {X Y : Finset ℕ} (sub : X⊆Y) :
    zoneSet c layout_ marks X⊆zoneSet c layout_ marks Y := by
  intro i hi
  obtain ⟨j,hj,key⟩ := Finset.mem_biUnion.mp hi
  exact Finset.mem_biUnion.mpr ⟨j,sub hj,key⟩

theorem one_zone (mem : i∈ids) :
    zone c layout_ marks i ⊆ zoneSet c layout_ marks ids :=
  fun _ hi => Finset.mem_biUnion.mpr ⟨i,mem,hi⟩

theorem Zoning.apart {X Y : Finset ℕ}
    (design : Zoning c m h source ids layout_ marks)
    (dis : ∀i∈X,i∉Y) :
    Disjoint (zoneSet c layout_ marks (ids∩X)) (zoneSet c layout_ marks (ids∩Y)) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨i,hi,hit⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨j,hj,seen⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨mi,left⟩ := Finset.mem_inter.mp hi
  obtain ⟨mj,right⟩ := Finset.mem_inter.mp hj
  exact Finset.disjoint_left.mp (design.split i mi j mj (fun eq => dis _ left (eq ▸ right))) hit seen

theorem Zoning.others
    (design : Zoning c m h source ids layout_ marks) (mi : i∈ids) :
    Disjoint (zone c layout_ marks i) (outsideZones c layout_ marks ids i) := by
  apply Finset.disjoint_left.mpr
  intro p hit seen
  obtain ⟨j,hj,key⟩ := Finset.mem_biUnion.mp seen
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
  exact Finset.disjoint_left.mp (design.split _ mi _ mem ne.symm) hit key

theorem OffBranch.entry (apart : OffBranch c ids layout_ marks A height nodeX)
    (live : nodeX.1∈ids) : Disjoint A (zone c layout_ marks nodeX.1) :=
  apart.off.mono_right (one_zone (Finset.mem_inter.mpr ⟨live,List.mem_toFinset.mpr List.mem_cons_self⟩))

theorem OffBranch.sub
    (apart : OffBranch c ids layout_ marks A height nodeX) (live : nodeX.1∈ids) :
    A ⊆ outsideZones c layout_ marks ids nodeX.1 := by
  intro p hp
  obtain ⟨i,hi,seen⟩ := Finset.mem_biUnion.mp (apart.covered hp)
  have ne : i≠nodeX.1 := fun eq => Finset.disjoint_left.mp (apart.entry live) hp (eq ▸ seen)
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_erase.mpr ⟨ne,hi⟩,seen⟩

theorem OffBranch.below {child : Tier (n+1)}
    (apart : OffBranch c ids layout_ marks A height nodeX)
    (sub : ∀i∈nodes (n+1) child,i∈nodes (height+1) nodeX) :
    OffBranch c ids layout_ marks A n child :=
  ⟨apart.covered,apart.off.mono_right (zoneSet_mono (Finset.inter_subset_inter
    (Finset.Subset.refl _) (fun _ hi => List.mem_toFinset.mpr (sub _ (List.mem_toFinset.mp hi)))))⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
