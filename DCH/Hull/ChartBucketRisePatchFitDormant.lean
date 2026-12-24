module

public import DCH.Hull.ChartBucketRisePatchFitLocal
import Mathlib.Tactic

/-! Each unvisited internal page is writable on the new heap. The changed layout index cannot occur in the protected subtree. -/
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

def inventory (c : Config) (own : Rows 6) (ids : Finset ℕ) (layout_ : ℕ→Layout) :=
  ids.filter (fun i => c.active i ∧ ∀p∈(layout_ i).mask (c.page i),p∈own.keys)

theorem Layer.in_inventory
    (layer : Layer c m h source epoch fb ids layout_ height nodeX)
    (seen : Preserves h own) : nodeX.1∈inventory c own ids layout_ := by
  have mem : nodeX.1∈ids := by
    cases height <;> rw [Layer] at layer <;> exact layer.1
  exact Finset.mem_filter.mpr ⟨mem,layer.active,(layer.stored.physical.save seen).live⟩

structure FrozenBranch (c post : Config) (m b : Fleet) (own h k : Rows 6)
    (epoch out : Epoch) (j : ℕ) : Prop where
  expansion : Expanded c post m b own k epoch.tree.fresh epoch.db
  prior : Preserves h own
  later : Preserves h k
  blocked : c.page j∉h.keys
  counter : out.tree.fresh=epoch.tree.fresh+2
  limit : ∀i,post.active i → i<out.tree.fresh

theorem FrozenBranch.lower
    (saved : FrozenBranch c post m b own h k epoch out j)
    (old : Layer c m h source epoch fb ids layout_ height nodeX)
    (cached : Cached out.tree.extents (height+1) nodeX)
    (newLayout : Layout) :
    Layer post b k source out fb (inventory c own ids layout_) (Function.update layout_ j newLayout)
      height nodeX := by
  induction height with
  | zero =>
    have ne : nodeX.1≠j := fun eq => saved.blocked
      (eq ▸ old.stored.physical.live _ List.mem_cons_self)
    have mem := old.in_inventory saved.prior
    rw [Layer] at old ⊢
    rw [Function.update_of_ne ne]
    have tab := saved.expansion.writable old.2.2 saved.prior saved.later
    exact ⟨mem,check tab.table cached saved.limit,tab⟩
  | succ n ih =>
    have ne : nodeX.1≠j := fun eq => saved.blocked
      (eq ▸ old.stored.physical.live _ List.mem_cons_self)
    have mem := old.in_inventory saved.prior
    rw [Layer] at old ⊢
    rw [Cached] at cached
    have data := old.2.2.1
    have after_ := saved.expansion.data (reserve_more data.stored saved.prior) (data.more saved.later)
    rw [Function.update_of_ne ne,saved.counter]
    refine ⟨mem,cached.1,after_,SymbolicPath.well_map old.2.2.2 ?_⟩
    intro y layer hy
    exact ih layer (well_item cached.2 hy)

theorem FrozenBranch.of_fit
    (done : InPlace c post m b own source epoch fb height nodeX yT layout_ x u.heap (mask dst.heap frame.keys))
    (made : FitReturn c post m b own frame source epoch fb height nodeX yT layout_ x before mid r u dst remaining)
    (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame)
    (ret : SymbolicFit c epoch x height nodeX yT)
    (info : Snapshot post epoch (Split.inserted c epoch x) height yT) :
    let z := bottom c x height nodeX
    FrozenBranch c post m b own (mask own (touched c layout_ z remaining))
      (mask dst.heap frame.keys) epoch (Split.inserted c epoch x) z.1 := by
  refine ⟨done.expansion,mask_keep _ _,made.reclaimed.subheap eq dis,?_,ret.fresh_,info.limit⟩
  rw [mask_keys]
  exact fun hit => (Finset.mem_sdiff.mp hit).2 (Finset.mem_union_left _
    (List.mem_toFinset.mpr List.mem_cons_self))

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
