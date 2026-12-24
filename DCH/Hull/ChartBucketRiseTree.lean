module

public import DCH.Hull.ChartBucketRiseParentData
public import DCH.Hull.ChartBucketSeekTerms
import Mathlib.Tactic

/-! A hierarchy carries one physical layout per internal page. Its
children recursively satisfy the same representation. The layouts
are local, while the caller's key rows can be shared. -/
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

def Layer (c : Config) (m : Fleet) (h source : Rows 6) (epoch : Epoch) (fb : Row)
    (ids : Finset ℕ) (layout : ℕ→Layout) : ∀n,Tier (n+1) → Prop
  | 0,z => z.1∈ids ∧ Checked c epoch z ∧ Writable c m h source fb z (layout z.1)
  | n+1,t => t.1∈ids ∧ epoch.tree.extents t.1=Sentinels.Symbolic.self (n+2) t ∧
      Data c m h source fb epoch.tree.fresh n t (layout t.1) ∧
      Well (n+1) (Layer c m h source epoch fb ids layout n) t.2.dir

structure Hierarchy (c : Config) (m : Fleet) (h source : Rows 6) (epoch : Epoch) (fb : Row)
    (n : ℕ) (t : Tier (n+1)) (ids : Finset ℕ) (layout : ℕ→Layout) : Prop where
  root_ : epoch.tree.root=.live (n+1) t
  ptr : c.root=.ptr (c.page t.1)
  layers : Layer c m h source epoch fb ids layout n t
  distinct : ∀i∈ids,∀j∈ids,i≠j → ∀p∈(layout i).mask (c.page i),p∉(layout j).mask (c.page j)
  limit : ∀i,c.active i → i<epoch.tree.fresh
  public_ : Public c h

variable {ids : Finset ℕ} {layout_ : ℕ→Layout}

namespace Layer
variable (old : Layer c m h source epoch fb ids layout_ height nodeX)
include old

theorem cached : Cached epoch.tree.extents (height+1) nodeX := by
  induction height with
  | zero => rw [Layer] at old;exact old.2.1.cached
  | succ n ih =>
    rw [Layer] at old
    rw [Cached]
    exact ⟨old.2.1,old.2.2.2.weaken (fun _ page => ih page)⟩

theorem stored : Reserved c m h (c.page nodeX.1) (layout_ nodeX.1) := by
  cases height with
  | zero => rw [Layer] at old;exact old.2.2.reserved
  | succ => rw [Layer] at old;exact old.2.2.1.stored

theorem active : c.active nodeX.1 := by
  cases height with
  | zero => rw [Layer] at old;exact old.2.2.active
  | succ => rw [Layer] at old;exact old.2.2.1.active

theorem terms : Terms c h fb (height+1) nodeX := by
  induction height with
  | zero =>
    rw [Layer] at old
    rw [Terms]
    have tab := old.2.2.table
    apply with_members old.2.1.members
    intro y _ mem
    have present : PairPage.item c y ∈ PageCollectMachine.items (store c nodeX).dir := by
      change _∈PageCollectMachine.items (Page.named c.tag (treeNamed c.tag 0) nodeX.2.dir)
      rw [items_named]
      exact List.mem_map_of_mem mem
    obtain ⟨_,_,child,eq,seat,_⟩ := aligned tab.alignment present
    have name : y.1=child.1 := congrArg (fun e => e.data.1) eq
    have key : Key.named c.tag y.2=Key.named c.tag child.2 := congrArg (fun e => e.data.2) eq
    obtain ⟨live,pg,use⟩ := seat.mono ((layout_ nodeX.1).subset _ _)
    rw [Terms]
    refine ⟨(layout_ nodeX.1).slot child.1,?_,?_,?_,?_⟩
    · rw [name];exact live
    · rw [name];exact pg
    · intro α addr slot t at_ same
      rw [key]
      rw [name] at at_
      exact use.bound addr slot t at_ same
    · exact use.closed
  | succ n ih =>
    rw [Layer] at old
    rw [Terms]
    exact old.2.2.2.weaken (fun _ page => ih page)

theorem editable : Editable c h source fb height nodeX := by
  induction height with
  | zero => rw [Layer] at old;rw [Editable];exact ⟨_,old.2.2.table⟩
  | succ n ih =>
    rw [Layer] at old
    rw [Editable]
    exact old.2.2.2.weaken (fun _ page => ih page)

end Layer

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
