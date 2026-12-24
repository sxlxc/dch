module

public import DCH.Hull.ChartBucketRisePatchTrioMark
import Mathlib.Tactic

/-! The concrete split, registration and pairing program produces the three disjoint writable zones. -/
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

include all_
theorem trio_zones
    (seed_ : Seeded post epoch fb z l k' p names dst (frame.keys∪images post b))
    (cached : Cached epoch.tree.extents 1 z)
    (full : 2*degree c.exponent≤z.2.arity) (pos : 0<degree c.exponent)
    (clear : ∀i,marker u.heap a.descriptor=some (.ptr i) → i∉source.keys) :
    let L := ChildEdit.first a r epoch j (degree c.exponent) ord nav
    let R := second a r epoch j (degree c.exponent) d hd ord' nav'
    let i := epoch.tree.fresh
    let layout_ := front i (z.1,l) (platform names z) L R
    ∃mk ml mr,Zoning P b' (mask dst.heap frame.keys) source {i,z.1,i+2} layout_ (trio i (z.1,l) mk ml mr) := by
  let L := ChildEdit.first a r epoch j (degree c.exponent) ord nav
  let R := second a r epoch j (degree c.exponent) d hd ord' nav'
  let T := platform names z
  let i := epoch.tree.fresh
  have st := all_.st
  have ln := all_.ln
  have joint := ln.detached.joint
  have made := all_.made
  obtain ⟨ml,mr,original,lptr,rptr,free,apart⟩ := divided_zones all_
  obtain ⟨mk,house⟩ := shelter all_ seed_
  obtain ⟨_,_,low,high⟩ := registration all_
  obtain ⟨lphys,rphys⟩ := contains st made
  have lhs : Storage v.heap (c.page z.1) (b (c.page z.1)) L :=
    ⟨lphys,made.split_.leftChildren,made.split_.left.head,st.header⟩
  have rhs : Storage v.heap p (Enrol.start hd) R :=
    ⟨rphys,made.split_.rightChildren,made.split_.right.head,rfl⟩
  obtain ⟨_,lkeep,_⟩ := parts st made
  have owns : source.keys⊆v.heap.keys :=
    (Payload.kept st.payload).trans ((Payload.kept lkeep).trans (Payload.kept (L.subset _ _)))
  have top := crown all_ cached full pos
  have left_ := top.children.first
  have right_ := top.children.second
  have addr := (ln.old _ ((st.g.active _).mpr (Or.inr st.active))).2.1.trans (st.g.address _ st.active)
  have older := ln.earlier
  have lc : a.descriptor∉frame.keys := fun hit =>
    off (Payload.kept lkeep (all_.inside (Finset.mem_union_left _ hit))) (by simp [Layout.mask,ChildEdit.first,updated])
  have rc : d∉frame.keys := by
    intro hit
    have mem := Payload.kept (parts st made).2.2 (all_.inside (Finset.mem_union_left _ hit))
    exact off mem (by simp [Layout.mask,second])
  have lp : marker (mask dst.heap frame.keys) a.descriptor=some (.ptr ml) := by
    rw [Shield.marker,lookup_mask _ lc];exact low.trans lptr
  have rp : marker (mask dst.heap frame.keys) d=some (.ptr mr) := by
    rw [Shield.marker,lookup_mask _ rc];exact high.trans rptr
  refine ⟨mk,ml,mr,Zoning.triple (right:=(i+2,k')) older.ne' (by dsimp;omega) (by dsimp [i];omega)
    (Reserved.zoneEntry top.parent top.active joint house.here top.keys ?_)
    (Reserved.zoneEntry left_.reserved left_.active joint lp left_.table.keys (clear _ original))
    (Reserved.zoneEntry right_.reserved right_.active joint rp right_.table.keys (fun hi => free (Payload.kept st.payload hi)))
    ?_ ?_ ?_⟩
  · intro hit
    exact house.fresh _ (owns hit) (Finset.mem_insert_self ..)
  · change Disjoint _ (envelope L (P.page z.1) ml)
    rw [addr]
    exact Finset.disjoint_right.mpr fun _ hi => house.fresh _ ((Finset.insert_subset
      (marker_live lhs lptr) (fun _ hit => lhs.live _ (List.mem_toFinset.mp hit))) hi)
  · change Disjoint _ (envelope R (P.page (epoch.tree.fresh+2)) mr)
    rw [ln.sibling.1]
    exact Finset.disjoint_right.mpr fun _ hi => house.fresh _ ((Finset.insert_subset
      (marker_live rhs rptr) (fun _ hit => rhs.live _ (List.mem_toFinset.mp hit))) hi)
  · change Disjoint (envelope L (P.page z.1) ml) (envelope R (P.page (epoch.tree.fresh+2)) mr)
    rw [addr,ln.sibling.1];exact apart

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
