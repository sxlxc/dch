module

public import DCH.Hull.ChartBucketRiseOrder
import Mathlib.Tactic

/-! A height-two root after a split carries a full writable layout for
each child and the parent. The descriptor order is recovered from
the machine writes. Both child bounds are available for a new ascent. -/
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


open Carry (Tip)

structure Crown (c : Config) (m : Fleet) (h source : Rows 6) (fb : Row)
    (i : ℕ) (left right : Parent) (L R T : Layout) : Prop where
  pub : Public c h
  active : c.active i
  parent : Reserved c m h (c.page i) T
  ordinary : T.ordinary.length≤25
  history : T.history.length≤28
  canonical : NavigationTraversal.Canonical (upperStore c left right).dir
  keys : Preserves source (T.kept (c.page i) h)
  children : Two c m h source fb left right L R
  spine : ∃one two,T.children=[one,two] ∧ one.descriptor=L.descriptor ∧ two.descriptor=R.descriptor ∧
      L.descriptor≠R.descriptor
  first : ∀j∈L.mask (c.page left.1),j∉T.mask (c.page i)
  second : ∀j∈R.mask (c.page right.1),j∉T.mask (c.page i)
  low : Tip fb c.tag (Arena.project (masked T (c.page i) h (images c m))) L.descriptor
      (Carry.key c c.page 1 left)
  high : Tip fb c.tag (Arena.project (masked T (c.page i) h (images c m))) R.descriptor
      (Carry.key c c.page 1 right)

theorem Crown.move {left right : Parent} {L R T : Layout}
    (old : Crown c m h source fb i left right L R T)
    (archive : Archive c h m epoch (frozen c m h) fb)
    (payload : Preserves source (frozen c m h)) (step : (atExtra c e').step h k m b out.db) :
    Crown (atExtra c e') b k source fb i left right L R T := by
  have live := archive.index.joint.allocated _ old.active
  have mv := advance archive old.pub step old.parent live
  refine ⟨mv.public_,old.active,reserved archive old.pub step old.parent live,old.ordinary,old.history,
    old.canonical,?_,both archive old.pub step payload old.children,old.spine,old.first,old.second,
    move_tip (c:=c) mv old.children.first.active old.low,move_tip (c:=c) mv old.children.second.active old.high⟩
  intro j row rd
  rw [←mv.unchanged] at payload
  exact (T.outside _ _ (off (Finmap.mem_of_lookup_eq_some (old.keys _ _ rd)))).trans
    (mask_keep _ _ _ _ (payload _ _ rd))

variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)
include all_


theorem crown (cached : Cached epoch.tree.extents 1 z)
    (full : 2*degree c.exponent≤z.2.arity) (pos : 0<degree c.exponent) :
    Crown P b' (mask dst.heap frame.keys) source fb epoch.tree.fresh (z.1,l) (epoch.tree.fresh+2,k')
      (first a r epoch j (degree c.exponent) ord nav)
      (second a r epoch j (degree c.exponent) d hd ord' nav') (platform names z) := by
  have ln := all_.ln
  have root := ln.top.built
  obtain ⟨left,right,input⟩ := separate all_
  obtain ⟨one,two⟩ := tips all_
  have order := order_ all_
  refine ⟨all_.public_,(ln.active _).mpr (Or.inl rfl),?_,root.ordinary,root.history,?_,input,
    writable all_ cached full pos,order,left,right,one,two⟩
  · rw [ln.main.1]
    exact root_reserved ln.top _ (fun _ hi => ln.live (Finset.mem_union_left _ hi)) (by rw [ln.images])
  · obtain ⟨_,_,_,_,dir,_⟩ := root.created.directory
    simp only [upperStore,branch,tree,ln.tag]
    exact dir.canonical

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
