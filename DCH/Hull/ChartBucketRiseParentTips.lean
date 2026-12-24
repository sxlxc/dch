module

public import DCH.Hull.ChartBucketRiseChildTip
import Mathlib.Tactic

/-! Both resident descriptors carry their exact current low and high
key through parent construction. Prove the same facts in the parent
complement used by the next repack and after a secondary transition. -/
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

def platform (names : Names) (z : Parent) :=
  rootLayout names.desc names.header names.ord names.nav names.spine
    (fun i => if i=z.1 then names.low else names.high)

theorem move_tip (mv : PageMotion c m h epoch fb p a e' b k out)
    (active : c.active z.1)
    (old : Tip fb c.tag (Arena.project (masked a p h (images c m))) d (Carry.key c c.page 1 z)) :
    Tip fb c.tag (Arena.project (masked a p k (images c b))) d (Carry.key c c.page 1 z) :=
  ⟨(mv.lower.ref old.1).mono mv.memory,Carry.to_slot (mv.bounds active rfl old.2)⟩

variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)
include all_


theorem shadow :
    Preserves (mask names.first (frame.keys∪images post b))
      (masked (platform names z) (P.page epoch.tree.fresh) (mask dst.heap frame.keys) (images P b')) := by
  rw [masked_union,all_.ln.images,all_.ln.main.1]
  exact NavigationSpliceRepack.hide (under all_.ln.top) _

theorem tips :
    let upper := masked (platform names z) (P.page epoch.tree.fresh) (mask dst.heap frame.keys) (images P b')
    Tip fb P.tag (Arena.project upper) a.descriptor (Carry.key P P.page 1 (z.1,l)) ∧
      Tip fb P.tag (Arena.project upper) d (Carry.key P P.page 1 (epoch.tree.fresh+2,k')) := by
  have ln := all_.ln
  have st := all_.st
  have made := all_.made
  let upper := masked (platform names z) (P.page epoch.tree.fresh) (mask dst.heap frame.keys) (images P b')
  have hidden : Preserves upper (mask dst.heap frame.keys) :=
    fun _ _ rd => (platform names z).subset _ _ _ _ (mask_keep _ _ _ _ rd)
  have tip (i) (hit : marker u.heap a.descriptor=some (.ptr i)) : i∉frame.keys∪images post b :=
    fun h => (Finset.mem_union.mp h).elim (all_.intact.tip _ hit) (st.tip _ hit)
  obtain ⟨lo,hi,left,right⟩ := made.operands all_.inside tip st ln.earlier
  obtain ⟨lhs,rhs⟩ := reservation all_
  have both : PageEditMachine.Kept (Arena.project (mask v.heap (frame.keys∪images post b)))
      (Arena.project upper) :=
    fun i row rd => NavigationSpliceRepack.projected (shadow all_) _ _ (ln.add.projected _ i row rd)
  have different : z.1≠epoch.tree.fresh+2 := by have := ln.earlier;omega
  have addrL : pointers post epoch p (branch post (z.1,l))=P.page z.1 := by
    change Function.update post.page (epoch.tree.fresh+2) p z.1=_
    rw [Function.update_of_ne different,(ln.old _ ((st.g.active _).mpr (Or.inr st.active))).2.1]
  have addrR : pointers post epoch p (branch post (epoch.tree.fresh+2,k'))=P.page (epoch.tree.fresh+2) :=
    (Function.update_self ..).trans ln.sibling.1.symm
  have one := from_bound (left.bound.mono both) addrL lhs.physical hidden
  have two := from_bound (right.bound.mono both) addrR rhs.physical hidden
  have datum (id_ : ℕ) (y : Parent) :
      PageResidentMachine.item id_ (branch post y).2.dir=Carry.datum P id_ 0 y.2 := by
    rw [←Carry.datum_eq P _ _ _ (treeNamed P.tag 0)]
    simp only [branch,tree,ln.tag]
    rfl
  rw [datum] at one two
  rw [ln.tag]
  exact ⟨one,two⟩

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
