module

public import DCH.Hull.ChartBucketRisePort
import Mathlib.Tactic

/-! Execute the report operand read, key insertion and output-register
publication as one finite six-field command. -/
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

open Perturb Filter IntervalTree.BTree
variable {ticket : Point→ℕ} {ids : List ℕ} {rs : List Sentinels.Symbolic.Report} {η : ℝ}

local notation "ρ" => NavigationRoute.port
variable {before_ found : Full}

open Maintenance
open Sentinels.Symbolic (powers)
variable {xs : List Leaf} {rep : Sentinels.Symbolic.Report}

namespace Adapter
open Renew (Cursor)
open Feed (Pins)
variable {before afterM : Renew.Mem} {row : Batch.Cell}


def fee (N M : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) := budget N M c epoch x+15

private theorem more {time price : ℕ} (pay : Paid M c post P epoch xs x m b ids ticket rs time price) :
    Paid M c post P epoch xs x m b ids ticket rs (9+1+(time+1+4)) (price+15) := by
  filter_upwards [pay] with η bill
  intro p sep
  have := bill p sep
  omega

theorem call_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (logical : Stream.Legal c epoch ids ticket rs)
    (old : Framed post m before.heap frame (interim c epoch xs) fb q z a w)
    (valid : Checked post (interim c epoch xs) z) (cont : Continuation c post q q fb)
    (cursor : Cursor post w (.ptr j) before) (field : Fin 6) (rd : q.lookup j=some row)
    (ptr : row field=.ptr i) (extra : Fin width_→Word)
    (key_ : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (degree_ : extra 0=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃t : Renew.Mem,∃e : Fin width_→Word,∃P b' n,(call field).Runs (before.extend extra) (t.extend e) n
        (peak before.size c (interim c epoch xs) x) ∧
      t.reg (Renew.high 1)=P.root ∧ Pins before t ∧
      Finished post P b' (interim c epoch xs) x fb q frame before.heap t.heap (t.reg (Renew.high 2)) ∧
      Paid M c post P epoch xs x m b' ids ticket rs n (fee N M c (interim c epoch xs) x) := by
  have lower : before.size≤peak before.size c (interim c epoch xs) x := by unfold peak;omega
  obtain ⟨u,first,heap,arg,atNode,tag,d,held⟩ := setup_runs old cursor field rd ptr extra
  have start : (base u).heap=before.heap := heap
  have here : Framed post m (base u).heap frame (interim c epoch xs) fb q z a w := by rw [start];exact old
  obtain ⟨t,P,b',n,go,root_,done,paid⟩ := entry_runs limit compareTime large logical here valid cont
    ((wide u).extra (K:=16)) ((input u).extra (K:=width_)) key_ arg atNode tag (d.trans degree_)
  obtain ⟨v,run,eq,r₀,r₁,keep⟩ := bridge_runs u go
  obtain ⟨out,e,last,final_,root,nav,packet,lines⟩ := save_runs v
  have same : (base u).size=before.size := congrArg (fun h => h.keys.card) heap
  rw [same] at run
  have both := Routine.seq_runs (lane 6) first (Routine.seq_runs (lane 6) run last)
  refine ⟨out,e,P,b',_,both.mono le_rfl (max_le lower (max_le le_rfl run.output_size)),
    root.trans (r₀.trans root_),⟨packet.trans ((keep _).trans (held _)),lines.trans ((keep _).trans (held _))⟩,
    ?_,more paid⟩
  rw [final_,eq,nav,r₁,←start]
  exact done

end Adapter

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
