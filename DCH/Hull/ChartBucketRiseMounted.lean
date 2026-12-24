module

public import DCH.Hull.ChartBucketRiseChecks
import Mathlib.Tactic

/-! Bundle the logical hierarchy and all three editable layouts. This
representation survives secondary updates, with no exclusion on the
number of secondary rows allocated and retired by the update. -/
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


def Mounted (c : Config) (m : Fleet) (h source : Rows 6) (epoch : Epoch) (fb : Row) :=
  ∃i left right L R T,epoch.tree.root=.live 2 (Sentinels.Symbolic.pair i left right) ∧
    c.root=.ptr (c.page i) ∧ epoch.tree.extents i=Sentinels.Symbolic.self 2 (Sentinels.Symbolic.pair i left right) ∧
    i≠left.1 ∧ i≠right.1 ∧ left.1≠right.1 ∧
    Checked c epoch left ∧ Checked c epoch right ∧ Crown c m h source fb i left right L R T

def Again (c : Config) (m : Fleet) (h source : Rows 6) (epoch : Epoch) (fb : Row) (w : Word) :=
  (∃z a,Ready c m h epoch fb source z a w ∧ Checked c epoch z) ∨ Mounted c m h source epoch fb

theorem Mounted.move (old : Mounted c m h source epoch fb)
    (archive : Archive c h m epoch (frozen c m h) fb) (payload : Preserves source (frozen c m h))
    (step : (atExtra c e').step h k m b out.db) (same : out.tree=epoch.tree) :
    Mounted (atExtra c e') b k source out fb := by
  obtain ⟨i,l,r,L,R,T,root_,ptr,ext,lo,hi,ne,left,right,data⟩ := old
  exact ⟨i,l,r,L,R,T,by rw [same,root_],ptr,by rw [same,ext],lo,hi,ne,left.extra same _,
    right.extra same _,data.move archive payload step⟩

theorem Mounted.same (old : Mounted c m h source epoch fb) (same : out.tree=epoch.tree) :
    Mounted c m h source out fb := by
  obtain ⟨i,l,r,L,R,T,root_,ptr,ext,lo,hi,ne,left,right,data⟩ := old
  exact ⟨i,l,r,L,R,T,by rw [same,root_],ptr,by rw [same,ext],lo,hi,ne,left.extra same c.extra,
    right.extra same c.extra,data⟩

variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)
include all_


theorem mounted (tab : Table c h source fb z a)
    (finite : ∀i,c.active i → i<epoch.tree.fresh) (root_ : epoch.tree.root=.live 1 z)
    (cached : Cached epoch.tree.extents 1 z) (full : 2*degree c.exponent≤z.2.arity)
    (pos : 0<degree c.exponent) (fresh : (site c x z).entry.data.1≠epoch.tree.fresh+1)
    (dec : order c x 1 z=o) (miss : o≠.eq) (rate : post.exponent=c.exponent) :
    Mounted P b' (mask dst.heap frame.keys) source (Split.staged P epoch x) fb := by
  have older := all_.ln.earlier
  have limit (i) (hi : P.active i) : i<epoch.tree.fresh+3 := by
    rw [all_.ln.active,all_.st.g.active] at hi
    rcases hi with rfl|rfl|rfl|old
    · omega
    · omega
    · omega
    · have := finite i old;omega
  obtain ⟨left,right⟩ := checks tab cached finite older full all_.made.outcome limit
  rw [(all_.staged root_ cached fresh dec miss rate).1]
  refine ⟨epoch.tree.fresh,(z.1,l),(epoch.tree.fresh+2,k'),_,_,_,rfl,all_.root_,?_,?_,?_,?_,left,right,
    crown all_ cached full pos⟩
  · exact Function.update_self ..
  · exact older.ne'
  · change epoch.tree.fresh≠epoch.tree.fresh+2;omega
  · change z.1≠epoch.tree.fresh+2;omega

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
