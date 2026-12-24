module

public import DCH.Hull.ChartBucketRiseRegions
import Mathlib.Tactic

/-! Publish the returned root, its update sidecar and both resident
operands of the pending split. The frame is excluded from all key reads. -/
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


structure Published (c : Config) (m : Fleet) (epoch : Epoch) (x : Leaf) (fb : Row)
    (source frame : Rows 6) (dst : Split.Log.Mem) (ev : Sentinels.Symbolic.Event) : Prop where
  root : dst.reg 0=c.root
  ptr : c.root=.ptr (c.page ev.parent)
  archive : Archive c (mask dst.heap frame.keys) m (Split.staged c epoch x)
    (frozen c m (mask dst.heap frame.keys)) fb
  stable : Stream.Stable c (mask dst.heap frame.keys) m (Split.staged c epoch x) fb (dst.reg 1)
  caller : Preserves frame dst.heap
  payload : Preserves source (frozen c m (mask dst.heap frame.keys))
  keys : Catalog c source epoch fb
  allocation : (Split.staged c epoch x).tree.fresh=epoch.tree.fresh+3
  actual : (Split.changed c epoch x).events=[ev]
  left : dst.reg 47=.ptr (c.page ev.old)
  right : dst.reg 48=.ptr (c.page ev.sibling)
  upper : Split.Log.Region (mask dst.heap frame.keys) (frozen c m (mask dst.heap frame.keys))
    fb c.tag (c.page ev.old) 3 (Key.named c.tag ev.leftHigh)
  lower : Split.Log.Region (mask dst.heap frame.keys) (frozen c m (mask dst.heap frame.keys))
    fb c.tag (c.page ev.sibling) 2 (Key.named c.tag ev.rightLow)

def returnSide : Local := (PairPage.returnSide.code 0).bank 16

variable {names : Names}

namespace Installed
variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)
include all_


theorem return_runs (root_ : epoch.tree.root=.live 1 z) (cached : Cached epoch.tree.extents 1 z)
    (fresh : (site c x z).entry.data.1≠epoch.tree.fresh+1)
    (dec : order c x 1 z=o) (miss : o≠.eq) (rate : post.exponent=c.exponent)
    (full : 2*degree c.exponent≤z.2.arity) (pos : 0<degree c.exponent) :
    ∃t,returnSide.Runs dst t 4 dst.size ∧ t.heap=dst.heap ∧
      Published P b' epoch x fb source frame t (event epoch z epoch.tree.fresh l k') := by
  obtain ⟨side,lo,hi,data,old,ready⟩ := all_.archive cached full pos
  obtain ⟨target,actual⟩ := all_.staged root_ cached fresh dec miss rate
  rw [←target] at old ready
  have high := all_.ln.root_.trans (congrArg Word.ptr all_.ln.main.1.symm)
  obtain ⟨t,run,eq,root,tag⟩ := returnSide_runs old.index data.active.1 data.base high
  let out := t.extend (dst.extra (R:=47) (K:=16))
  have call := (PairPage.returnSide.code 0).bank_runs (dst.extra (R:=47) (K:=16)) run
  rw [Store.extend_base] at call
  obtain ⟨_,_,left⟩ := data.left
  obtain ⟨_,_,right⟩ := data.right
  have arg : out.reg 0=P.root := (Flat.low t (dst.extra (R:=47) (K:=16)) 0).trans
    (root.trans (high.trans all_.root_.symm))
  have side_ : out.reg 1=.ptr side := (Flat.low t (dst.extra (R:=47) (K:=16)) 1).trans tag
  have lookup : out.heap=dst.heap := eq
  have addr : P.page z.1=post.page z.1 :=
    (all_.ln.old _ ((all_.st.g.active _).mpr (Or.inr all_.st.active))).2.1
  refine ⟨out,call,lookup,arg,all_.root_,?_,?_,?_,?_,all_.ln.catalog all_.st.keys_,by rw [target];rfl,actual,?_,?_,?_,?_⟩
  · rw [lookup];exact old
  · rw [lookup,side_];exact ready
  · rw [lookup];exact all_.caller
  · rw [lookup];exact all_.payload
  · exact all_.ln.first.trans (congrArg Word.ptr addr.symm)
  · exact all_.ln.second.trans (congrArg Word.ptr all_.ln.sibling.1.symm)
  · rw [lookup]
    exact (regions old.index.joint all_.public_ data.active.2.1 left).2
  · rw [lookup]
    exact (regions old.index.joint all_.public_ data.active.2.2 right).1

end Installed
end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
