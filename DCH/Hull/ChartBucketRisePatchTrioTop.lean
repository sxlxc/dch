module

public import DCH.Hull.ChartBucketRisePatchTrioChildren
import Mathlib.Tactic

/-! A newly paired root supports a patch before its first directory refresh. -/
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

theorem paired_item {id : Branch→ℕ} {t : Parent}
    (tag : P.tag=post.tag) (where_ : id (branch post t)=P.page t.1) :
    Patch.addressed id (entry (branch post t))=Carry.key P P.page 1 t := by
  change PageResidentMachine.item (id (branch post t)) (branch post t).2.dir=Carry.datum P (P.page t.1) 0 t.2
  rw [where_,←Carry.datum_eq P _ _ _ (treeNamed P.tag 0)]
  simp only [branch,tree,tag]
  rfl

include all_
theorem trio_top
    (seed_ : Seeded post epoch fb z l k' p names dst (frame.keys∪images post b)) :
    Room (mask (mask dst.heap frame.keys) (images P b')) fb P.tag (P.page epoch.tree.fresh)
      (platform names z) (namedStore P P.page 1
        (Sentinels.Symbolic.pair epoch.tree.fresh (z.1,l) (epoch.tree.fresh+2,k'))) := by
  have ln := all_.ln
  have st := all_.st
  have earlier := ln.earlier
  have addr : pointers post epoch p (branch post (z.1,l))=P.page z.1 := by
    change Function.update post.page (epoch.tree.fresh+2) p z.1=_
    rw [Function.update_of_ne (show z.1≠epoch.tree.fresh+2 by omega),
      (ln.old _ ((st.g.active _).mpr (Or.inr st.active))).2.1]
  have addr' : pointers post epoch p (branch post (epoch.tree.fresh+2,k'))=P.page (epoch.tree.fresh+2) :=
    (Function.update_self ..).trans ln.sibling.1.symm
  have ready := (show Seed _ _ _ _ _ _ _ _ from seed_).state
  rw [rootPair,paired_item ln.tag addr,paired_item ln.tag addr',←ln.main.1,←ln.tag] at ready
  rw [mask_union,ln.images]
  exact ready

theorem trio_standing
    (seed_ : Seeded post epoch fb z l k' p names dst (frame.keys∪images post b))
    (ptr : u.reg 45=.ptr (c.page z.1)) (count : u.reg 26=.scalar ((degree c.exponent:ℕ):ℝ))
    (rightCount : u.reg 48=.scalar ((z.2.arity+1-degree c.exponent:ℕ):ℝ))
    (cached : Cached epoch.tree.extents 1 z)
    (full : 2*degree c.exponent≤z.2.arity) (pos : 0<degree c.exponent)
    {time peak} (exec : Rise.divide.Runs u v time peak)
    (clear : ∀i,marker u.heap a.descriptor=some (.ptr i) → i∉source.keys) :
    let L := ChildEdit.first a r epoch j (degree c.exponent) ord nav
    let R := second a r epoch j (degree c.exponent) d hd ord' nav'
    let i := epoch.tree.fresh
    let layout_ := front i (z.1,l) (platform names z) L R
    let ids := ({i,z.1,i+2} : Finset ℕ)
    let h := mask dst.heap frame.keys
    ∃marks,Zoning P b' h source ids layout_ marks ∧
      Standing P b' h source fb ids layout_ marks 1
        (Sentinels.Symbolic.pair i (z.1,l) (i+2,k')) := by
  obtain ⟨marks,design,lhs,rhs⟩ := trio_children all_ seed_ ptr count rightCount cached full pos exec clear
  refine ⟨marks,design,?_,?_⟩
  · simp only [Sentinels.Symbolic.pair,front,ite_true]
    exact trio_top all_ seed_
  intro e he
  simp only [Sentinels.Symbolic.pair,Sentinels.Symbolic.Page.link,Sentinels.Symbolic.Page.items,
    List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl
  · exact lhs
  · exact rhs

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
