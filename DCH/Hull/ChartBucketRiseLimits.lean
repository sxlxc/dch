module

public import DCH.Hull.ChartBucketRiseHierarchy
import Mathlib.Tactic

/-! The protected old terminal extents remain exact after both fresh
registrations. New terminal and header allocation cannot collide with
the lower slot because it was read from the retained part of the heap. -/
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

namespace Installed
variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)
include all_


theorem maskedView : Preserves (masked a (c.page z.1) u.heap (frame.keys∪images post b))
    (mask (mask dst.heap frame.keys) (images P b')) := by
  rw [mask_union,all_.ln.images]
  exact all_.view

theorem leaf {y : Child} {n : ℕ}
    (seat : Seat post (masked a (c.page z.1) u.heap (frame.keys∪images post b)) fb y n) :
    let own := mask dst.heap frame.keys
    Enrol.Extent P.tag own (frozen P b' own) fb (b' (P.page y.1)).header (Sentinels.Symbolic.self 0 y) := by
  let src := masked a (c.page z.1) u.heap (frame.keys∪images post b)
  let own := mask dst.heap frame.keys
  let k := mask own (images P b')
  have old := all_.st.old
  have prior : Preserves src u.heap := fun _ _ rd => a.subset _ _ _ _ (mask_keep _ _ _ _ rd)
  have after_ : Preserves src k := all_.maskedView
  have exposed : PairPage.Opaque (Arena.project k) (P.area b') :=
    (closed all_.detached.joint all_.public_).shield
  obtain ⟨_,side,_,_,_,hdr,edge,hit,_⟩ := old.limits _ seat.live
  obtain ⟨_,rd,addr,_⟩ := (old.index.joint.fleet.slots _ (old.index.joint.allocated _ seat.live)).ports
  obtain ⟨h,s,t,⟨_,read,top⟩,⟨_,head,ptr⟩,⟨_,lhs,low⟩,⟨_,rhs,high⟩,lo,hi,lvalid,hvalid⟩ :=
    (seat.tip (Locate.addr post 0) (fun _ => n) rfl rfl).get
  obtain rfl := Option.some.inj ((NavigationSpliceRepack.projected prior _ _ read).symm.trans (LeafPage.data rd))
  have eq : h=(b (post.page y.1)).header := Word.ptr.inj (top.symm.trans addr)
  subst h
  obtain rfl := Option.some.inj ((NavigationSpliceRepack.projected prior _ _ head).symm.trans (LeafPage.data hdr))
  have eq : s=side := Word.ptr.inj (ptr.symm.trans edge)
  subst s
  obtain rfl := Option.some.inj (lhs.symm.trans rhs)
  obtain ⟨w,wrd,_⟩ := LeafPage.Numeric.physical lhs
  have live : side∈(a.kept (c.page z.1) u.heap).keys :=
    Finmap.mem_of_lookup_eq_some (mask_keep _ _ _ _ wrd)
  have keep := all_.keep (a.subset (c.page z.1) q) (a.mono (c.page z.1) old.reads)
  have older := keep _ _ ((a.outside _ _ (Flat.off live)).trans hit)
  have clean : side∉P.area b' := by
    have mem : side∈(mask dst.heap (P.area b')).keys := Finmap.mem_of_lookup_eq_some older
    rw [mask_keys] at mem
    exact (Finset.mem_sdiff.mp mem).2
  have later := NavigationSpliceRepack.projected after_
  obtain ⟨v,lookup,same⟩ := LeafPage.Numeric.physical (later _ _ head)
  obtain ⟨w',kept,rfl⟩ := LeafPage.Numeric.physical (later _ _ lhs)
  have exposed_ : (mask k (P.area b')).lookup side=some w' := (lookup_mask _ clean).trans kept
  dsimp only
  rw [(all_.ln.old _ seat.live).2.2.1]
  apply restore_extent (c:=P) (m:=b')
  rw [all_.ln.tag]
  refine ⟨v,side,w',n,t,lookup,(congrFun same 3).trans ptr,exposed_,low,high,⟨?_,lvalid⟩,⟨?_,hvalid⟩⟩
  · rw [mask_project];exact exposed.cut (lo.mono later)
  · rw [mask_project];exact exposed.cut (hi.mono later)

end Installed
end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
