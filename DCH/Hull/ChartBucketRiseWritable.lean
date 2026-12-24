module

public import DCH.Hull.ChartBucketRiseAccess
import Mathlib.Tactic

/-! Both children produced by the actual split are ready for another
page splice. The theorem includes the ownership, history and canonical
packing certificates needed by the next traversal. -/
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


structure Two (c : Config) (m : Fleet) (h source : Rows 6) (fb : Row)
    (x y : Parent) (a b : Layout) : Prop where
  first : Writable c m h source fb x a
  second : Writable c m h source fb y b
  apart : ∀i∈a.mask (c.page x.1), i∉b.mask (c.page y.1)

variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)
include all_


theorem writable (cached : Cached epoch.tree.extents 1 z)
    (full : 2*degree c.exponent≤z.2.arity) (pos : 0<degree c.exponent) :
    Two P b' (mask dst.heap frame.keys) source fb (z.1,l) (epoch.tree.fresh+2,k')
      (first a r epoch j (degree c.exponent) ord nav)
      (second a r epoch j (degree c.exponent) d hd ord' nav') := by
  let g := degree c.exponent
  let L := first a r epoch j (degree c.exponent) ord nav
  let R := second a r epoch j (degree c.exponent) d hd ord' nav'
  have made := all_.made
  have st := all_.st
  have ln := all_.ln
  obtain ⟨left,right⟩ := reservation all_
  obtain ⟨sep,lk,rk⟩ := parts st made
  have la := (st.g.active _).mpr (Or.inr st.active)
  have old := ln.old _ la
  have addr := old.2.1.trans (st.g.address _ st.active)
  have fresh := (ln.active _).mpr (Or.inr (Or.inl (rfl : epoch.tree.fresh+2=epoch.tree.fresh+2)))
  have len : (entries c epoch x z o).length=z.2.arity+1 := st.prep.length
  have tag := ln.tag.trans st.g.tag
  obtain ⟨rows,nd⟩ := all_.guarded.ready j
  have seq : L.children ++ R.children=joined r j := List.take_append_drop g _
  rw [←seq,List.map_append,List.nodup_append] at nd
  obtain ⟨aL,aR⟩ := shapes cached full made.outcome
  have arL : l.arity=g := congrArg (fun s => s.arity) aL
  have arR : k'.arity=z.2.arity+1-g := congrArg (fun s => s.arity) aR
  obtain ⟨_,_,_,_,ldir,_⟩ := made.split_.left.directory
  obtain ⟨_,_,_,_,rdir,_⟩ := made.split_.right.directory
  refine ⟨?_,?_,?_⟩
  · apply access all_ left old.1 _ (List.forall₂_take g rows)
      (items tag cached full pos st.prep.length made.outcome z.1).1 nd.1 _
      made.ordinary made.history ldir.canonical
    · rw [addr]
      exact lk
    · rw [List.length_take,len,arL]
      unfold g
      omega
  · apply access all_ right fresh _ (List.forall₂_drop g rows)
      (items tag cached full pos st.prep.length made.outcome (epoch.tree.fresh+2)).2 nd.2.1 _
      made.ordinary' made.history' rdir.canonical
    · rw [ln.sibling.1]
      exact rk
    · rw [List.length_drop,len,arR]
  · simp only [addr,ln.sibling.1]
    exact sep

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
