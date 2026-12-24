module

public import DCH.Hull.ChartBucketRisePatchTrioBottom
import Mathlib.Tactic

/-! The nonlocal rows of either bottom page are precisely the new parent and its other child. -/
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

variable {ids : Finset ℕ} {layout_ : ℕ→Layout} {marks : ℕ→ℕ}
    {left right : Parent} {mk ml mr : ℕ}

variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)

theorem triple_left
    (lo : i≠left.1) (hi : i≠right.1) (ne : left.1≠right.1) :
    outsideZones c (front i left T L R) (trio i left mk ml mr) {i,left.1,right.1} left.1=
      envelope T (c.page i) mk∪envelope R (c.page right.1) mr := by
  have eq : ({i,left.1,right.1} : Finset ℕ).erase left.1={i,right.1} := by
    ext j
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    grind
  rw [outsideZones,eq]
  simp [zoneSet,zone,front,trio,hi.symm,ne.symm]

theorem triple_right
    (lo : i≠left.1) (hi : i≠right.1) (ne : left.1≠right.1) :
    outsideZones c (front i left T L R) (trio i left mk ml mr) {i,left.1,right.1} right.1=
      envelope T (c.page i) mk∪envelope L (c.page left.1) ml := by
  have eq : ({i,left.1,right.1} : Finset ℕ).erase right.1={i,left.1} := by
    ext j
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    grind
  rw [outsideZones,eq]
  simp [zoneSet,zone,front,trio,lo.symm]

theorem Zoning.distinct
    (design : Zoning c m h source ids layout_ marks)
    (mi : i∈ids) (mj : j∈ids) (ne : i≠j) : c.page i≠c.page j := by
  intro eq
  have hit : c.page i∈zone c layout_ marks i :=
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr List.mem_cons_self)
  rw [eq] at hit
  exact Finset.disjoint_left.mp (design.split _ mi _ mj ne) hit
    (Finset.mem_insert_of_mem (List.mem_toFinset.mpr List.mem_cons_self))

theorem lower_back (old : ResidentRoot c m (mask h A) fb z f side left_ right_) :
    Back c h z.1 := by
  obtain ⟨v,_,rd,_,link,_⟩ := old.link
  exact ⟨v,mask_keep _ _ _ _ rd,link⟩

theorem flags_match (a : Layout) (r : Splice) (epoch : Epoch) (post : Config) (y : Child) :
    flags a r epoch (PairPage.item post y).data=Function.update a.slot (epoch.tree.fresh+1) r.loc y.1 := by
  change (if y.1=epoch.tree.fresh+1 then r.loc else a.slot y.1)=_
  by_cases eq : y.1=epoch.tree.fresh+1 <;> simp [eq]

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
