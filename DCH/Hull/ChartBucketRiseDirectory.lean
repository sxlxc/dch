module

public import DCH.Hull.ChartBucketRiseLower
import Mathlib.Tactic

/-! Join the two verified lower pages under the registered root.
The output carries query and historical routing on the framed heap. -/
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

namespace Linked
variable {names : Names}
    (ln : Linked c post m b src dst epoch z l k' p hd hd' f fb A names)
include ln


theorem upper (left : Children c (mask dst.heap A) fb (z.1,l) f)
    (right : Children c (mask dst.heap A) fb (epoch.tree.fresh+2,k') f)
    (active : c.active z.1) (head : hd=(m (c.page z.1)).header)
    (back : Back c src.heap z.1) (safe : c.page z.1∉A ∧ p∉A) :
    ∃s lo hi,Upper post b (mask dst.heap A) fb epoch.tree.fresh (z.1,l)
      (epoch.tree.fresh+2,k') f (offsets z names.low names.high) s lo hi := by
  have old := ln.old _ active
  have different : z.1≠epoch.tree.fresh+2 := by have := ln.earlier;omega
  have addrL : pointers c epoch p (branch c (z.1,l))=post.page z.1 := by
    change Function.update c.page (epoch.tree.fresh+2) p z.1=_
    rw [Function.update_of_ne different,old.2.1]
  have addrR : pointers c epoch p (branch c (epoch.tree.fresh+2,k'))=post.page (epoch.tree.fresh+2) :=
    (Function.update_self ..).trans ln.sibling.1.symm
  have baseL : hd=(b (post.page z.1)).header := by rw [old.2.2.1,head]
  have baseR : hd'=(b (post.page (epoch.tree.fresh+2))).header := by rw [ln.sibling.1,ln.sibling.2];rfl
  obtain ⟨ls,lu,dataL⟩ := ln.lower ln.left addrL baseL (ln.extend back active safe.1) left
  obtain ⟨rs,ru,dataR⟩ := ln.lower ln.right addrR baseR (ln.backRight safe.2) right
  have same (e) (mem : e∈PageCollectMachine.items (upperStore c (z.1,l) (epoch.tree.fresh+2,k')).dir) :
      Locate.addr post 1 e.data=pointers c epoch p e.data := by
    change e∈[entry (branch c (z.1,l)),entry (branch c (epoch.tree.fresh+2,k'))] at mem
    rcases List.mem_cons.mp mem with rfl|rest
    · exact addrL.symm
    · obtain rfl := List.mem_singleton.mp rest
      exact addrR.symm
  have shape : upperStore post (z.1,l) (epoch.tree.fresh+2,k')=
      upperStore c (z.1,l) (epoch.tree.fresh+2,k') := by simp only [upperStore,branch,tree,ln.tag]
  have exterior : names.page∉A := fun hit => (ln.top.built.apart _ (ln.live hit)).2.2.2.1 rfl
  have protected_ : names.header∉A := fun hit => (ln.top.built.apart _ (ln.live hit)).2.2.2.2.2 rfl
  obtain ⟨rt,s,lo,hi,⟨_,hit,ptr⟩,⟨row,lookup,edge⟩,stored,nav⟩ := visible_names same ln.top.proof
  obtain ⟨page,rd,arg⟩ := ln.topBack
  obtain rfl := Option.some.inj (hit.symm.trans (LeafPage.data rd))
  refine ⟨s,lo,hi,?_,?_,?_,?_,?_,different,?_,old.1,?_⟩
  · rw [shape,ln.main.1,lookup_mask _ exterior,mask_project]
    exact ⟨page,rt,rd,ptr,arg,stored⟩
  · rw [shape,ln.tag,mask_project]
    exact nav
  · rw [ln.main.1,ln.main.2,mask_project]
    exact ⟨row,(lookup_mask _ protected_).trans lookup,edge⟩
  · have offset : offsets z names.low names.high (branch post (z.1,l))=names.low :=
      ite_eq_left (show z.1=z.1 from rfl)
    rw [offset]
    exact ⟨ls,lu,dataL⟩
  · have offset : offsets z names.low names.high (branch post (epoch.tree.fresh+2,k'))=names.high :=
      ite_eq_right different.symm
    rw [offset]
    exact ⟨rs,ru,dataR⟩
  · exact (ln.active _).mpr (Or.inl rfl)
  · exact (ln.active _).mpr (Or.inr (Or.inl rfl))

end Linked
end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
