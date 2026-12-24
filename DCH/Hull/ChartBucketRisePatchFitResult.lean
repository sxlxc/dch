module

public import DCH.Hull.ChartBucketRisePatchFitExport
import Mathlib.Tactic

/-! Identify the logical result of a successful fit at an arbitrary height. The published hierarchy gains one leaf and no split event. -/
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

variable {yT : Tier (height+1)}

def Single (c : Config) (epoch : Epoch) (x : Leaf) (n : ℕ) (t y : Tier (n+1)) :=
  ∀j,growth c x epoch.tree.fresh j (n+1) t=⟨.one y,[],epoch.tree.fresh+2⟩

theorem Single.upper
    (lower : Single c epoch x height (Carry.child c x (height+1) parent) child_) :
    Single c epoch x (height+1) parent (updatedParent c x height parent child_) := by
  intro j
  rw [growth_one (show (growth c x epoch.tree.fresh parent.1 (height+1)
    (Carry.child c x (height+1) parent)).result=.one child_ from by rw [lower]),lower]

theorem Restored.single
    (trace : Restored c m fb k source first layout_ x n₀ origin updated height nodeX yT)
    (lower : Single c epoch x n₀ origin updated) : Single c epoch x height nodeX yT := by
  induction trace with
  | root => exact lower
  | up _ _ _ _ ih => exact ih lower.upper

structure SymbolicFit (c : Config) (epoch : Epoch) (x : Leaf)
    (height : ℕ) (t y : Tier (height+1)) : Prop where
  single : Single c epoch x height t y
  events : (Split.changed c epoch x).events=[]
  staged : Split.inserted c epoch x=Split.staged c epoch x
  root_ : (Split.inserted c epoch x).tree.root=.live (height+1) y
  fresh_ : (Split.inserted c epoch x).tree.fresh=epoch.tree.fresh+2
  db_ : (Split.inserted c epoch x).db=epoch.db
  bounds : (Split.inserted c epoch x).bounds=epoch.bounds

theorem Single.symbolic
    (one_ : Single c epoch x height nodeX yT)
    (root_ : epoch.tree.root=.live (height+1) nodeX) :
    SymbolicFit c epoch x height nodeX yT := by
  have hit := one_ epoch.tree.fresh
  unfold growth Carry.grow at hit
  have events : (Split.changed c epoch x).events=[] := by
    simp only [Split.changed,Sentinels.Symbolic.put,root_,hit]
  have staged : Split.inserted c epoch x=Split.staged c epoch x := by
    rw [←Split.inserted_eq,events]
    rfl
  refine ⟨one_,events,staged,?_,?_,?_,?_⟩
  all_goals simp only [staged,Split.staged,Split.changed,Sentinels.Symbolic.put,root_,hit]

theorem FitReturn.symbolic {y : Tier (height+1)}
    (made : FitReturn c post m b own frame source epoch fb height nodeX y layout_ x before mid r u dst remaining)
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_) :
    SymbolicFit c epoch x height nodeX y := by
  obtain ⟨_,_,_,_,_,_,_,edit,_,_,walk⟩ := made.restored
  have dec : order c x 1 (bottom c x height nodeX)=order c x (height+1) nodeX := by
    rw [order_aim c x 1,order_aim c x (height+1),start_.returned.focus];rfl
  exact (walk.single (fun j => SmallFix.symbolic edit dec start_.entered.lessOrGreater j)).symbolic state.root_

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
