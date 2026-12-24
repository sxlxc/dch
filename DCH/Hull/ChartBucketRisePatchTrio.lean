module

public import DCH.Hull.ChartBucketRisePatchFitLoop
import Mathlib.Tactic

/-! Ownership of three fresh zones after the first vertical split. -/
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

structure ZoneEntry (c : Config) (m : Fleet) (h source : Rows 6) (i : ℕ) (a : Layout) (j : ℕ) : Prop where
  active : c.active i
  ptr : marker h a.descriptor=some (.ptr j)
  live : envelope a (c.page i) j⊆h.keys
  secondary : Disjoint (envelope a (c.page i) j) (images c m)
  payload : Disjoint (envelope a (c.page i) j) source.keys

theorem Reserved.zoneEntry
    (held : Reserved c m h (c.page i) a)
    (active : c.active i)
    (joint : Joint c.registry c.extra c.pages c.page c.point k db.links m)
    (ptr : marker h a.descriptor=some (.ptr j))
    (saved : Preserves source (a.kept (c.page i) h))
    (fresh : j∉source.keys) : ZoneEntry c m h source i a j := by
  refine ⟨active,ptr,Finset.insert_subset (marker_live held.physical ptr)
    (fun _ hit => held.physical.live _ (List.mem_toFinset.mp hit)),?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro i' hi also
    rcases Finset.mem_insert.mp hi with eq|hit
    · exact held.tip j ptr (eq ▸ also)
    exact off (images_kept joint (joint.allocated _ active) held.physical.header held.private_ also)
      (List.mem_toFinset.mp hit)
  exact Finset.disjoint_right.mpr fun _ hi hit => (Finset.mem_insert.mp hit).elim
    (fun eq => fresh (eq ▸ hi)) (fun inside => off (Payload.kept saved hi) (List.mem_toFinset.mp inside))

theorem Zoning.of_entries
    (scope : ∀i∈ids,ZoneEntry c m h source i (layout_ i) (marks i))
    (split : ∀i∈ids,∀j∈ids,i≠j → Disjoint (zone c layout_ marks i) (zone c layout_ marks j)) :
    Zoning c m h source ids layout_ marks := by
  refine ⟨fun i hi => (scope i hi).active,fun i hi => (scope i hi).ptr,?_,split,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,hit⟩ := Finset.mem_biUnion.mp hi
    exact (scope j hj).live hit
  · apply Finset.disjoint_left.mpr
    intro i hi
    obtain ⟨j,hj,hit⟩ := Finset.mem_biUnion.mp hi
    exact Finset.disjoint_left.mp (scope j hj).secondary hit
  · apply Finset.disjoint_left.mpr
    intro i hi
    obtain ⟨j,hj,hit⟩ := Finset.mem_biUnion.mp hi
    exact Finset.disjoint_left.mp (scope j hj).payload hit

def trio (i : ℕ) (left : Parent) (mk ml mr : ℕ) (j : ℕ) :=
  if j=i then mk else if j=left.1 then ml else mr

theorem Zoning.triple
    (lo : i≠left.1) (hi : i≠right.1) (ne : left.1≠right.1)
    (parent_ : ZoneEntry c m h source i T mk)
    (lhs : ZoneEntry c m h source left.1 L ml)
    (rhs : ZoneEntry c m h source right.1 R mr)
    (offL : Disjoint (envelope T (c.page i) mk) (envelope L (c.page left.1) ml))
    (offR : Disjoint (envelope T (c.page i) mk) (envelope R (c.page right.1) mr))
    (apart : Disjoint (envelope L (c.page left.1) ml) (envelope R (c.page right.1) mr)) :
    Zoning c m h source {i,left.1,right.1} (front i left T L R) (trio i left mk ml mr) := by
  apply Zoning.of_entries
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl <;> simp only [front,trio,lo.symm,hi.symm,ne.symm,ite_true,ite_false] <;>
      first | exact parent_ | exact lhs | exact rhs
  · intro j hj k hk diff
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj hk
    rcases hj with hj|hj|hj <;> rcases hk with hk|hk|hk <;>
      rw [hj,hk] at diff ⊢ <;> try exact (diff rfl).elim
    all_goals
      simp only [zone,front,trio,lo.symm,hi.symm,ne.symm,ite_true,ite_false]
      first
      | exact offL
      | exact offR
      | exact apart
      | exact offL.symm
      | exact offR.symm
      | exact apart.symm

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
