module

public import DCH.Hull.ChartBucketRiseParentTips
import Mathlib.Tactic

/-! Identify the two entries in the new root’s exact physical child
spine. All rows owned by both children, and every external key source,
are outside the root’s ownership lists. -/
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


variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)
include all_


theorem includes : v.heap.keys⊆names.first.keys := by
  intro i hi
  by_cases hit : i=p
  · subst i
    obtain ⟨_,rd,_⟩ := all_.ln.add.back
    exact Finmap.mem_of_lookup_eq_some rd
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp hi
  exact Finmap.mem_of_lookup_eq_some ((all_.ln.add.same _ hi hit).trans rd)

theorem separate :
    let top := platform names z
    let L := first a r epoch j (degree c.exponent) ord nav
    let R := second a r epoch j (degree c.exponent) d hd ord' nav'
    (∀i∈L.mask (P.page z.1),i∉top.mask (P.page epoch.tree.fresh)) ∧
      (∀i∈R.mask (P.page (epoch.tree.fresh+2)),i∉top.mask (P.page epoch.tree.fresh)) ∧
      Preserves source (top.kept (P.page epoch.tree.fresh) (mask dst.heap frame.keys)) := by
  have ln := all_.ln
  have st := all_.st
  have made := all_.made
  obtain ⟨left,right⟩ := contains st made
  have addr := (ln.old _ ((st.g.active _).mpr (Or.inr st.active))).2.1.trans
    (st.g.address _ st.active)
  have away (i) (mem : i∈v.heap.keys) : i∉(platform names z).mask (P.page epoch.tree.fresh) := by
    rw [ln.main.1]
    exact apart ln.top _ _ (includes all_ mem)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [addr] at hi
    exact away i (real left made.split_.leftChildren made.split_.left.head _ hi)
  · intro i hi
    rw [ln.sibling.1] at hi
    exact away i (real right made.split_.rightChildren made.split_.right.head _ hi)
  · intro i row rd
    have live := Finmap.mem_of_lookup_eq_some (made.full _ _ (st.payload _ _ rd))
    rw [Layout.outside _ _ _ (away i live)]
    exact mask_keep _ _ _ _ (all_.payload i row rd)

theorem order_ :
    ∃one two,names.spine=[one,two] ∧ one.descriptor=a.descriptor ∧ two.descriptor=d ∧
      a.descriptor≠d := by
  have ln := all_.ln
  have st := all_.st
  have different : z.1≠epoch.tree.fresh+2 := by have := ln.earlier;omega
  obtain ⟨one,two,cells_,left,right⟩ := ln.top.built.order
  change Held _ (Function.update post.page (epoch.tree.fresh+2) p z.1) _ _ at left
  change Held _ (Function.update post.page (epoch.tree.fresh+2) p (epoch.tree.fresh+2)) _ _ at right
  rw [Function.update_of_ne different,st.g.address _ st.active] at left
  rw [Function.update_self] at right
  obtain ⟨lhs,rhs,_⟩ := registration all_
  have keep := NavigationSpliceRepack.projected ln.top.save
  have descL := descriptor lhs
  have descR := descriptor rhs
  have ldesc : one.descriptor=a.descriptor :=
    Word.ptr.inj (Carry.field_unique (left.mono keep) descL)
  have rdesc : two.descriptor=d :=
    Word.ptr.inj (Carry.field_unique (right.mono keep) descR)
  refine ⟨one,two,cells_,ldesc,rdesc,?_⟩
  intro eq
  apply (parts st all_.made).1 a.descriptor
  · simp [Layout.mask,first,updated]
  · simp [Layout.mask,second,eq]

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
