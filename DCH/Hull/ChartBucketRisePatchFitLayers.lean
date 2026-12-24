module

public import DCH.Hull.ChartBucketRisePatchFitDormant
import Mathlib.Tactic

/-! Reconstitute a recursive writable hierarchy by combining the repaired path with protected subtrees. -/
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

def Shelves (c : Config) (m : Fleet) (h source : Rows 6) (epoch : Epoch) (fb : Row)
    (ids : Finset ℕ) (layout_ : ℕ→Layout) (x : Leaf) :
    (height : ℕ) → Tier (height+1) → Prop
  | 0,_ => True
  | n+1,t =>
    let z := Carry.child c x (n+1) t
    (∀e∈t.2.dir.items,e.data.1≠z.1 → Layer c m h source epoch fb ids layout_ n e.data) ∧
    Shelves c m h source epoch fb ids layout_ x n z

structure BeforePath (c : Config) (m : Fleet) (own h source : Rows 6) (epoch : Epoch) (fb : Row)
    (ids : Finset ℕ) (layout_ : ℕ→Layout) (x : Leaf) (n : ℕ) (t : Tier (n+1)) : Prop where
  clean : SymbolicPath.Clean epoch n t
  layer : Layer c m own source epoch fb ids layout_ n t
  sides : Shelves c m h source epoch fb ids layout_ x n t

theorem BeforePath.down
    (prior_ : BeforePath c m own h source epoch fb ids layout_ x (height+1) parent) :
    BeforePath c m own h source epoch fb ids layout_ x height (Carry.child c x (height+1) parent) := by
  obtain ⟨clean,layers,side_⟩ := prior_
  rw [Layer] at layers
  rw [Shelves] at side_
  exact ⟨clean.down x c,(retrace (powers c.tag) x layers.2.2.2 []).1,side_.2⟩

def AfterPath (c post : Config) (b : Fleet) (own k source : Rows 6) (out : Epoch) (fb : Row)
    (ids : Finset ℕ) (layout_ : ℕ→Layout) (j : ℕ) (a : Layout) (n : ℕ) (t : Tier (n+1)) :=
  Layer post b k source out fb (inventory c own ids layout_) (Function.update layout_ j a) n t

theorem BeforePath.ascend
    (prior_ : BeforePath c m own h source epoch fb ids layout_ x (height+1) parent)
    (saved : FrozenBranch c post m b own h k epoch out j)
    (selected : (epoch.tree.extents j).height=1)
    (data : Data c m k source fb epoch.tree.fresh height (updatedParent c x height parent yT) (layout_ parent.1))
    (cached : Cached out.tree.extents (height+2) (updatedParent c x height parent yT)) :
    Cached out.tree.extents (height+1) yT ∧
    (AfterPath c post b own k source out fb ids layout_ j a height yT →
      AfterPath c post b own k source out fb ids layout_ j a (height+1) (updatedParent c x height parent yT)) := by
  have stored := prior_.layer.stored
  have mem := prior_.layer.in_inventory (fun _ _ rd => rd)
  obtain ⟨clean,layers,side_⟩ := prior_
  rw [Layer] at layers
  rw [Shelves] at side_
  have earlier := clean.cached
  rw [Cached] at earlier cached
  obtain ⟨siblings,prev,_,others⟩ := SymbolicPath.contexts_nodes c x (parent:=parent) earlier.2 yT
  have dis := (List.nodup_cons.mp (prev.nodup_iff.mp clean.unique)).2.disjoint
  have ne : parent.1≠j := by
    intro eq
    rw [←eq,layers.2.1] at selected
    change height+2=1 at selected
    omega
  obtain ⟨ls,rs,_,wrap⟩ := SymbolicPath.contexts c x (t:=parent) earlier.2
  have hit : Sentinels.Symbolic.entry (height+1) yT∈(updatedParent c x height parent yT).2.dir.items := by
    rw [updatedParent]
    dsimp only
    rw [wrap]
    exact List.mem_append_right _ List.mem_cons_self
  refine ⟨well_item cached.2 hit,?_⟩
  intro next
  have upgraded := saved.expansion.data (parent:=updatedParent c x height parent yT) stored data
  unfold AfterPath
  rw [Layer]
  refine ⟨mem,cached.1,?_,SymbolicPath.well_map cached.2 ?_⟩
  · rw [saved.counter,Function.update_of_ne (show (updatedParent c x height parent yT).1≠j from ne)]
    exact upgraded
  · intro y valid member
    rcases others _ member with same|⟨earlier_,belongs⟩
    · have same' : y=yT := congrArg (fun e => e.data) same
      rw [same'];exact next
    · have sibling : y.1≠(Carry.child c x (height+1) parent).1 :=
        fun eq => dis List.mem_cons_self (eq ▸ belongs y.1 List.mem_cons_self)
      exact saved.lower (side_.1 _ earlier_ sibling) valid a

theorem Restored.relayer
    (trace : Restored c m fb k source epoch.tree.fresh layout_ x n₀ origin updated height nodeX yT)
    (prior_ : BeforePath c m own h source epoch fb ids layout_ x height nodeX)
    (saved : FrozenBranch c post m b own h k epoch out j)
    (selected : (epoch.tree.extents j).height=1)
    (cached : Cached out.tree.extents (height+1) yT) (a : Layout) :
    BeforePath c m own h source epoch fb ids layout_ x n₀ origin ∧
    Cached out.tree.extents (n₀+1) updated ∧
    (AfterPath c post b own k source out fb ids layout_ j a n₀ updated →
      AfterPath c post b own k source out fb ids layout_ j a height yT) := by
  induction trace with
  | root => exact ⟨prior_,cached,id⟩
  | up _ _ data _ ih =>
    obtain ⟨older,current,pass⟩ := ih prior_ cached
    obtain ⟨below,step⟩ := older.ascend (a:=a) saved selected data current
    exact ⟨older.down,below,fun next => pass (step next)⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
