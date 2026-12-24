module

public import DCH.Hull.ChartBucketRisePatchFitZoneTransfer
import Mathlib.Tactic

/-! All off-path internal pages retain the exact editable layout and child pin configuration. -/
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

theorem OwnedTree.view_under
    (old : OwnedTree c m h source epoch fb ids layout_ marks (height+1) parent)
    (stored : BuiltIn c m h source fb ids layout_ marks (height+1) parent)
    (design : Zoning c m h source ids layout_ marks)
    (joint : Joint c.registry c.extra c.pages c.page c.point h epoch.db.links m)
    (apart : OffBranch c ids layout_ marks A (height+1) parent) :
    PageView (mask (mask h A) (images c m)) fb c.tag (c.page parent.1) (layout_ parent.1)
      (namedStore c c.page (height+1) parent) := by
  have layer := old.layout
  rw [Layer] at layer
  rw [BuiltIn] at stored
  have sub : Preserves (mask (mask h A) (images c m)) (mask h (images c m)) := hide (mask_keep h A) _
  apply stored.1.move (design.pointer layer.1) _ sub
  · intro elem hit
    obtain ⟨e,he,rfl⟩ := identify_child (c:=c) layer.2.2.2 hit
    have child_ := (old.child he).isolate (old.stored_child he) design joint (apart.below (nodes_below he))
    exact child_.bound
  · intro i hi
    have free := Finset.disjoint_right.mp (apart.entry layer.1) hi
    simp only [mask_lookup,ite_eq_right free]

theorem OffBranch.different
    (apart : OffBranch c ids layout_ marks A height nodeX)
    (mi : nodeX.1∈ids) (blocked : c.page j∈A) : nodeX.1≠j := by
  rintro rfl
  exact Finset.disjoint_left.mp (apart.entry mi) blocked
    (Finset.mem_insert_of_mem (List.mem_toFinset.mpr List.mem_cons_self))

theorem OwnedTree.unedited
    (old : OwnedTree c m own source epoch fb ids layout_ marks height nodeX)
    (built : BuiltIn c m own source fb ids layout_ marks height nodeX)
    (mv : MovedZones c post m own source ids layout_ marks j a)
    (ext : Expanded c post m b own k epoch.tree.fresh epoch.db)
    (joint : Joint c.registry c.extra c.pages c.page c.point own epoch.db.links m)
    (design : Zoning post b k source ids (Function.update layout_ j a) marks)
    (blocked : c.page j∈A)
    (keep : Preserves (mask own A) k)
    (apart : OffBranch c ids layout_ marks A height nodeX) :
    BuiltIn post b k source fb ids (Function.update layout_ j a) marks height nodeX := by
  induction height with
  | zero =>
    have layer := old.layout
    rw [Layer] at layer
    have ne := apart.different layer.1 blocked
    rw [BuiltIn]
    exact mv.bottom ext joint design layer.1 ne
      (fun _ _ rd => keep _ _ (mask_subset (apart.sub layer.1) _ _ _ rd)) built
  | succ n ih =>
    have projected_ := old.view_under built mv.previous joint apart
    have page_ := (old.isolate built mv.previous joint apart).layer
    rw [Layer] at page_
    have ne := apart.different page_.1 blocked
    have same := ext.same (page_.2.2.1.more keep)
    rw [BuiltIn,Function.update_of_ne ne,mv.addr _ page_.1,same,ext.growth_.tag]
    have through : Preserves (mask (mask own A) (images c m)) (mask k (images post b)) := by
      have lower : Preserves (mask (mask own A) (images c m)) (mask k (images c m)) := hide keep _
      exact fun _ _ rd => mask_subset ext.image _ _ _ (lower _ _ rd)
    exact ⟨projected_.more through,fun _ hit => ih (old.child hit) (old.stored_child hit) (apart.below (nodes_below hit))⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
