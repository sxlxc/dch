module

public import DCH.Hull.ChartBucketRiseSweep
import Mathlib.Tactic

/-! The complete root event path pushes its log, reverses it, runs the
historical reassignment machine and releases both temporary stacks. -/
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

open Arena (clearedRows)
open Split.Log (estimate Raw)
variable {view : Rows 6}

variable {u' v' : Device} {e₀ : Fin width_→Word}


def process : DeviceCode := .seq (slot_ 62) (capture.bank width_)
  (.seq (slot_ 62) (RegisterMap.program Split.Log.dispatch window) (clean.bank width_))

theorem process_runs (limit : NavigationCompare.clock=N) (large : 256≤c.exponent)
    (logical : Packet.Current c epoch) (pub : Published c m epoch x fb source frame src ev)
    (e : Fin width_→Word) :
    ∃t b k,process.Runs (src.extend e) t (k+70) (c.space src.heap m+3+Buckets.spare c) ∧
      t.reg (slot_ 0)=c.root ∧ t.reg (slot_ 1)=src.reg 1 ∧
      Split.Log.Returned c epoch x (frozen c m (mask src.heap frame.keys)) fb (src.reg 1) src.heap t.heap m b ∧
      estimate N c epoch x m b k := by
  obtain ⟨dst,q,i,j,run,log⟩ := capture_runs pub
  have keep := mask_keep src.heap frame.keys
  have old := LeafPage.lift_archive pub.archive keep
  have ready := Split.Log.extended pub.stable keep
  let y := dst.extend e
  let a := RegisterMap.gather window y
  have raw : Raw c.page c.tag q fb (a.reg (Split.Log.low 0)) (a.reg (Split.Log.low 1)) (Split.changed c epoch x).events := by
    unfold a y
    rw [initial,initial];exact log.raw
  obtain ⟨z,b,k,go,spine,done,paid⟩ := evacuate_runs limit large a logical old ready log.temp raw
  let p := RegisterMap.store window y.reg z
  have call := RegisterMap.runs Split.Log.dispatch window y.reg go
  unfold a at call
  rw [RegisterMap.store_gather] at call
  let l := p.base (R:=63) (K:=width_)
  have head : l.reg 46=.ptr i := (unchanged z dst e 46).trans log.head
  obtain ⟨v,last,heap,r,s⟩ := clean_runs l spine log.temp.unique head
  let t := v.extend (p.extra (R:=63) (K:=width_))
  have sweep := clean.bank_runs (p.extra (R:=63) (K:=width_)) last
  unfold l at sweep
  rw [Store.extend_base] at sweep
  have all_ := Routine.seq_runs (slot_ 62) (capture.bank_runs e run) (Routine.seq_runs (slot_ 62) call sweep)
  change t.heap=clearedRows z.heap [i,j] at heap
  have space : c.space a.heap m=c.space src.heap m+2 := log.temp.space old.index
  have cap : p.size≤c.space a.heap m+(Split.changed c epoch x).events.length+Buckets.spare c := go.output_size
  have sz : src.size≤c.space src.heap m := old.index.space
  refine ⟨t,b,k,all_.mono (by omega) ?_,?_,?_,?_,paid⟩
  · change max (src.size+2) (max (c.space a.heap m+(Split.changed c epoch x).events.length+Buckets.spare c) p.size)≤_
    rw [pub.actual,List.length_singleton] at cap ⊢
    omega
  · have first : t.reg (slot_ 0)=v.reg 0 := by simp only [t,slot_,Store.extend,Fin.addCases_left]
    exact first.trans (r.trans ((unchanged z dst e 0).trans (log.root_.trans pub.root)))
  · have second : t.reg (slot_ 1)=v.reg 1 := by simp only [t,slot_,Store.extend,Fin.addCases_left]
    exact second.trans (s.trans ((unchanged z dst e 1).trans log.side_))
  · rw [heap];exact done

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
