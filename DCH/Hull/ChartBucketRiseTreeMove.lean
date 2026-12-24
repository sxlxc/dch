module

public import DCH.Hull.ChartBucketRiseTree
import Mathlib.Tactic

/-! An arbitrary secondary transaction preserves the entire recursive
hierarchy. Both outputs of the height-one editor instantiate this
representation, including the case of a newly created root. -/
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

variable {ids : Finset ℕ} {layout_ : ℕ→Layout}


theorem Layer.renew (old : Layer c m h source epoch fb ids layout_ height nodeX)
    (archive : Archive c h m epoch (frozen c m h) fb)
    (pub : Public c h) (payload : Preserves source (frozen c m h))
    (step : (atExtra c e').step h k m b out.db) (same : out.tree=epoch.tree) :
    Layer (atExtra c e') b k source out fb ids layout_ height nodeX := by
  induction height with
  | zero =>
    rw [Layer] at old ⊢
    exact ⟨old.1,old.2.1.extra same _,transition archive pub step payload old.2.2⟩
  | succ n ih =>
    rw [Layer] at old ⊢
    refine ⟨old.1,?_,?_,old.2.2.2.weaken (fun _ page => ih page)⟩
    · rw [same];exact old.2.1
    · rw [same]
      exact advance_page archive pub payload step old.2.2.1

theorem Hierarchy.renew (old : Hierarchy c m h source epoch fb height nodeX ids layout_)
    (archive : Archive c h m epoch (frozen c m h) fb)
    (payload : Preserves source (frozen c m h)) (step : (atExtra c e').step h k m b out.db)
    (same : out.tree=epoch.tree) :
    Hierarchy (atExtra c e') b k source out fb height nodeX ids layout_ := by
  have member := archive.index.joint.allocated _ old.layers.active
  have mv := advance archive old.public_ step old.layers.stored member
  exact ⟨by rw [same];exact old.root_,old.ptr,old.layers.renew archive old.public_ payload step same,
    old.distinct,by rw [same];exact old.limit,mv.public_⟩

theorem from_ready (old : Ready c m h epoch fb source z a w) (valid : Checked c epoch z) :
    Hierarchy c m h source epoch fb 0 z {z.1} (fun _ => a) := by
  refine ⟨old.root_,old.ptr,?_,?_,valid.limit,old.pub⟩
  · rw [Layer]
    exact ⟨Finset.mem_singleton_self _,valid,old.active,
      ⟨⟨old.contents,old.tab.spine,old.tab.head,old.header⟩,old.safe,old.tip⟩,old.tab,old.align⟩
  · intro i hi j hj ne
    exact (ne ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)).elim

theorem from_crown {left right : Parent}
    (root_ : epoch.tree.root=.live 2 (Sentinels.Symbolic.pair i left right)) (ptr : c.root=.ptr (c.page i))
    (extent : epoch.tree.extents i=Sentinels.Symbolic.self 2 (Sentinels.Symbolic.pair i left right))
    (lo : i≠left.1) (hi : i≠right.1) (ne : left.1≠right.1) (lc : Checked c epoch left)
    (rc : Checked c epoch right) (data : Crown c m h source fb i left right L R T) :
    ∃layout_,Hierarchy c m h source epoch fb 1 (Sentinels.Symbolic.pair i left right)
      {i,left.1,right.1} layout_ := by
  let f := fun j => if j=i then T else if j=left.1 then L else R
  have x : f i=T := by simp [f]
  have y : f left.1=L := by simp [f,lo.symm]
  have z : f right.1=R := by simp [f,hi.symm,ne.symm]
  have live := lc.limit
  have parent_ := on_pair data (live _ data.children.first.active) (live _ data.children.second.active)
  refine ⟨f,root_,ptr,?_,?_,lc.limit,data.pub⟩
  · rw [Layer]
    refine ⟨Finset.mem_insert_self ..,extent,?_,.link (.tip (t:=left) ?_) (.tip (t:=right) ?_)⟩
    · change Data _ _ _ _ _ _ _ _ (f i)
      rw [x];exact parent_
    · rw [Layer,y]
      exact ⟨by simp,lc,data.children.first⟩
    · rw [Layer,z]
      exact ⟨by simp,rc,data.children.second⟩
  · intro j hj p hp diff v mem other
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj hp
    rcases hj with rfl'|rfl'|rfl' <;> rcases hp with eq|eq|eq <;>
      rw [rfl',eq] at diff <;> try exact diff rfl
    all_goals
      rw [rfl'] at mem
      rw [eq] at other
      simp only [x,y,z] at mem other
      first
      | exact data.first _ mem other
      | exact data.first _ other mem
      | exact data.second _ mem other
      | exact data.second _ other mem
      | exact data.children.apart _ mem other
      | exact data.children.apart _ other mem

theorem from_again (old : Again c m h source epoch fb w) :
    ∃height nodeX ids layout_,Hierarchy c m h source epoch fb height nodeX ids layout_ := by
  rcases old with ⟨z,a,ready,valid⟩|⟨i,l,r,L,R,T,root_,ptr,ext,lo,hi,ne,left,right,data⟩
  · exact ⟨_,_,_,_,from_ready ready valid⟩
  · obtain ⟨_,state⟩ := from_crown root_ ptr ext lo hi ne left right data
    exact ⟨_,_,_,_,state⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
