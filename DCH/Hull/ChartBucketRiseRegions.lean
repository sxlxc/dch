module

public import DCH.Hull.ChartBucketRiseArchive
import Mathlib.Tactic

/-! The event key is read through both published child sidecars. The
historical key records themselves lie outside the mutable fleet. -/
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

variable {names : Names}



theorem regions (joint : Joint c.registry c.extra c.pages c.page c.point h db.links m)
    (pub : Public c h) (active : c.active z.1)
    (data : ResidentRoot c m (mask h (images c m)) fb z f side left_ right_) :
    Split.Log.Region h (frozen c m h) fb c.tag (c.page z.1) 2 (Key.named c.tag z.2.dir.low) ∧
    Split.Log.Region h (frozen c m h) fb c.tag (c.page z.1) 3 (Key.named c.tag z.2.dir.high) := by
  have keep := NavigationSpliceRepack.projected (mask_keep h (images c m))
  have op := (closed joint pub).shield
  obtain ⟨_,rd,header,_⟩ := (joint.fleet.slots _ (joint.allocated _ active)).ports
  obtain ⟨_,_,_,row,_,lo,hi,_,lv,hv⟩ := data.nav.get
  have arg : Held (Arena.project h) (c.page z.1) 1 (.ptr (m (c.page z.1)).header) := ⟨_,LeafPage.data rd,header⟩
  have l := op.cut lo
  have u := op.cut hi
  rw [←mask_project,mask_twice (images_inside c m)] at l u
  have lhs : (store c z).dir.low=Key.named c.tag z.2.dir.low := by
    simp [store,tree,treeNamed,Sentinels.Symbolic.RecordKeys.Store.named]
  have rhs : (store c z).dir.high=Key.named c.tag z.2.dir.high := by
    simp [store,tree,treeNamed,Sentinels.Symbolic.RecordKeys.Store.named]
  rw [←lhs,←rhs]
  exact ⟨⟨_,side,left_,arg,data.base.mono keep,⟨_,keep _ _ row,rfl⟩,l,lv⟩,
    ⟨_,side,right_,arg,data.base.mono keep,⟨_,keep _ _ row,rfl⟩,u,hv⟩⟩

theorem returnSide_runs (old : At c (mask v.heap A) m epoch) (active : c.active i)
    (base : Held (Arena.project (mask (mask v.heap A) (images c m))) (m (c.page i)).header 3 (.ptr side))
    (ptr : v.reg 0=.ptr (c.page i)) :
    ∃t,(PairPage.returnSide.code 0).Runs (v.base (R:=47) (K:=16)) t 4 v.size ∧
      t.heap=v.heap ∧ t.reg 0=v.reg 0 ∧ t.reg 1=.ptr side := by
  let s := v.base (R:=47) (K:=16)
  let a := (m (c.page i)).header
  obtain ⟨row,read,head,_⟩ := (old.joint.fleet.slots _ (old.joint.allocated _ active)).ports
  have rd := mask_keep _ _ _ _ read
  obtain ⟨_,hit,edge⟩ := base
  obtain ⟨hdr,lk,rfl⟩ := LeafPage.Numeric.physical hit
  have first : row 1=.ptr a := head
  have second : hdr 3=.ptr side := edge
  let t := (s.put 1 (.ptr a)).put 1 (.ptr side)
  have hd : s.heap.lookup a=some hdr := mask_keep _ _ _ _ (mask_keep _ _ _ _ lk)
  have exec : PairPage.returnSide.exec s=some t := by
    simp [PairPage.returnSide,ops,Script.exec,Atom.exec,show s.reg 0=.ptr (c.page i) from ptr,
      show s.heap.lookup (c.page i)=some row from rd,first,hd,second,Store.put,t]
  exact ⟨t,(PairPage.returnSide.sound 0 exec).1,rfl,rfl,rfl⟩

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
