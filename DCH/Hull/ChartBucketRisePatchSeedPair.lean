module

public import DCH.Hull.ChartBucketRisePatchCrossKept
import Mathlib.Tactic

/-! Every search from the freshly allocated two-child root can execute a subsequent replacement on either side. -/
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

variable {remaining : Finset ℕ} {left right : Parent} {mk : ℕ}

def front (i : ℕ) (left : Parent) (T L R : Layout) (j : ℕ) :=
  if j=i then T else if j=left.1 then L else R


theorem directions (c : Config) (x : Leaf) (i : ℕ) (left right : Parent) :
    let t := Sentinels.Symbolic.pair i left right
    (Carry.child c x 1 t=left ∧ siblings c x 0 t=[Carry.key c c.page 1 right]) ∨
    (Carry.child c x 1 t=right ∧ siblings c x 0 t=[Carry.key c c.page 1 left]) := by
  simp only [Carry.child,siblings,namedFocus,Up.focus,Sentinels.Symbolic.pair,Sentinels.Symbolic.Page.link,
    Sentinels.Symbolic.Page.seek]
  split
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

structure PairSupport (c : Config) (m : Fleet) (h source : Rows 6) (fb : Row) (i : ℕ)
    (left right : Parent) (T L R : Layout) (mk : ℕ) : Prop where
  room : Room h fb c.tag (c.page i) T (namedStore c c.page 1 (Sentinels.Symbolic.pair i left right))
  mark : marker h T.descriptor=some (.ptr mk)
  blank : (m (c.page i)).image=emptyImage
  low : Separate c h source fb left L (envelope T (c.page i) mk)
  high : Separate c h source fb right R (envelope T (c.page i) mk)
  awayL : Disjoint (envelope T (c.page i) mk) (L.mask (c.page left.1)).toFinset
  awayR : Disjoint (envelope T (c.page i) mk) (R.mask (c.page right.1)).toFinset
  boundL : ApartBound c h fb (envelope T (c.page i) mk) left right R
  boundR : ApartBound c h fb (envelope T (c.page i) mk) right left L

theorem PairSupport.usable
    (support : PairSupport c m h source fb i left right T L R mk)
    (lo : i≠left.1) (hi : i≠right.1) (ne : left.1≠right.1) :
    ∃allowed,Usable c m h source fb (front i left T L R) 1 (Sentinels.Symbolic.pair i left right) allowed ∅ := by
  have top : front i left T L R i=T := by simp [front]
  have l : front i left T L R left.1=L := by simp [front,lo.symm]
  have r : front i left T L R right.1=R := by simp [front,hi.symm,ne.symm]
  refine ⟨(L.mask (c.page left.1)).toFinset∪(R.mask (c.page right.1)).toFinset∪(T.mask (c.page i)).toFinset,?_⟩
  rw [Usable]
  simp only [show (Sentinels.Symbolic.pair i left right).1=i from rfl]
  rw [top]
  refine ⟨support.room,mk,support.mark,by simp,?_⟩
  intro x
  rw [Finset.union_empty]
  rcases directions c x i left right with ⟨chosen,others⟩|⟨chosen,others⟩
  · rw [chosen]
    refine ⟨_,support.awayL,?_,Finset.union_subset_union Finset.subset_union_left (Finset.Subset.refl _),?_,
      ?_⟩
    · simp [support.blank]
    · intro e mem
      rw [others] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact support.boundR
    · rw [Usable,l,bottomRange,l];exact ⟨support.low,Finset.Subset.refl _⟩
  · rw [chosen]
    refine ⟨_,support.awayR,?_,Finset.union_subset_union Finset.subset_union_right (Finset.Subset.refl _),?_,
      ?_⟩
    · simp [support.blank]
    · intro e mem
      rw [others] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact support.boundL
    · rw [Usable,r,bottomRange,r];exact ⟨support.high,Finset.Subset.refl _⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
