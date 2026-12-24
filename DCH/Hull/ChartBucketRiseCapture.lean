module

public import DCH.Hull.ChartBucketRiseMiss
public import DCH.Hull.ChartBucketSplitRecorded
import Mathlib.Tactic

/-! Serialize the one pending overflow in the actual repaired root. Both
separator operands come from its two new resident children. Keep the
root, sidecar and list head across the ensuing split cascade. -/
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

open Split.Log (high)
variable {ev : Sentinels.Symbolic.Event} {N M : ℕ}


theorem liftRegion {j : Fin 4} {addr : ℕ} {key : Key}
    (r : Split.Log.Region h q fb c.tag addr j key) (keep : Preserves h k) :
    Split.Log.Region k q fb c.tag addr j key := by
  obtain ⟨p,d,l,r,u,v,key⟩ := r
  have up := NavigationSpliceRepack.projected keep
  exact ⟨p,d,l,r.mono up,u.mono up,v.mono up,key⟩

def captureArgs : Split.Log.Code := ops [.assignment (.copy (Split.Log.pin 47) (high 0)),
  .assignment (.copy (Split.Log.pin 48) (high 1)),.assignment (.clear (high 3))]
def captureInput (s : Split.Log.Mem) :=
  ((s.put (high 0) (s.reg (Split.Log.pin 47))).put (high 1) (s.reg (Split.Log.pin 48))).put (high 3) .nil
def saveHead : Split.Log.Code := ops [.assignment (.copy (high 8) (Split.Log.pin 46)),
  .assignment (.copy (high 8) (high 0)),.assignment (.copy (Split.Log.pin 0) (high 1))]
def savedHead (s : Split.Log.Mem) :=
  ((s.put (Split.Log.pin 46) (s.reg (high 8))).put (high 0) (s.reg (high 8))).put (high 1) (s.reg (Split.Log.pin 0))
def capture : Local := .seq (high 13) (captureArgs.code (high 13))
  (.seq (high 13) (RegisterMap.program Split.Log.capture (Fin.natAddEmb 49)) (saveHead.code (high 13)))

structure Captured (c : Config) (m : Fleet) (epoch : Epoch) (x : Leaf) (fb : Row)
    (frame : Rows 6) (src dst : Split.Log.Mem) (q : Rows 6) (i j : ℕ) : Prop where
  temp : Payload.Temp src.heap (frozen c m (mask src.heap frame.keys)) dst.heap q [i,j]
  head : dst.reg (Split.Log.pin 46)=.ptr i
  root_ : dst.reg 0=src.reg 0
  side_ : dst.reg 1=src.reg 1
  raw : Split.Log.Raw c.page c.tag q fb (dst.reg (high 0)) (dst.reg (high 1)) (Split.changed c epoch x).events

theorem capture_runs (pub : Published c m epoch x fb source frame src ev) :
    ∃dst q i j,capture.Runs src dst 54 (src.size+2) ∧ Captured c m epoch x fb frame src dst q i j := by
  let y := captureInput src
  have init : captureArgs.exec src=some y := by
    simp [y,captureInput,captureArgs,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Split.Log.pin,high]
  let k := Fin.natAddEmb (m:=14) 49
  let a := RegisterMap.gather k y
  have left : a.reg 0=.ptr (c.page ev.old) := by
    change y.reg (high 0)=_
    simp [y,captureInput,Store.put,high]
    exact pub.left
  have right : a.reg 1=.ptr (c.page ev.sibling) := by
    change y.reg (high 1)=_
    simp [y,captureInput,Store.put,high]
    exact pub.right
  have keep := mask_keep src.heap frame.keys
  have archive := LeafPage.lift_archive pub.archive keep
  obtain ⟨v,q,j,i,run,temp,head,_,_,raw⟩ := Split.Log.capture_runs (page:=c.page) (xs:=[])
    a ev archive.reads (liftRegion (c:=c) pub.upper keep) (liftRegion (c:=c) pub.lower keep) left right rfl
  let t := RegisterMap.store k y.reg v
  have call := RegisterMap.runs Split.Log.capture k y.reg run
  unfold a at call
  rw [RegisterMap.store_gather] at call
  have end_ : saveHead.exec t=some (savedHead t) := by
    simp [saveHead,savedHead,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Split.Log.pin,high]
  have all_ := Routine.seq_runs (high 13) (captureArgs.sound (high 13) init).1
    (Routine.seq_runs (high 13) call (saveHead.sound (high 13) end_).1)
  have small : t.size≤src.size+2 := run.output_size
  have ptr : t.reg (high 8)=v.reg 8 := RegisterMap.inside k y.reg v.reg 8
  have same (j : Fin 49) : t.reg (Split.Log.pin j)=src.reg (Split.Log.pin j) := by
    have ne (i) : k i≠Split.Log.pin j := by
      intro eq
      have val := congrArg Fin.val eq
      change 49+i.val=j.val at val
      omega
    have keep : t.reg (Split.Log.pin j)=y.reg (Split.Log.pin j) := RegisterMap.outside k y.reg v.reg ne
    have diff (i) : Split.Log.pin j≠high i := Ne.symm (ne i)
    rw [keep]
    simp [y,captureInput,Store.put,Function.update_of_ne (diff _)]
  refine ⟨savedHead t,q,i,j,all_.mono (by decide) ?_,temp,?_,?_,?_,?_⟩
  · change max src.size (max (src.size+2) t.size)≤_
    omega
  · simp [savedHead,Store.put,Split.Log.pin,high];exact ptr.trans head
  · simp [savedHead,Store.put,Split.Log.pin,high];exact same 0
  · simp [savedHead,Store.put,Split.Log.pin,high];exact same 1
  · have l : (savedHead t).reg (high 0)=v.reg 8 := by
      simp [savedHead,Store.put,Split.Log.pin,high];exact ptr
    have r : (savedHead t).reg (high 1)=.ptr (c.page ev.parent) := (same 0).trans (pub.root.trans pub.ptr)
    rw [l,r,pub.actual];exact raw

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
