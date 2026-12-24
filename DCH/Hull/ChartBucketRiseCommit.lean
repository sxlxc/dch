module

public import DCH.Hull.ChartBucketRiseCall
public import DCH.Hull.ChartBucketFitPublish
import Mathlib.Tactic

/-! Commit the retire and publish pass against a chart of arbitrary
height. The endpoint catalog is preserved on the original source,
including a call that changed the root height. -/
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


structure Opened (c : Config) (m : Fleet) (h frame : Rows 6) (epoch : Epoch) (fb : Row)
    (q : Rows 6) (w : Word) : Prop where
  keep : Preserves frame h
  archive : Archive c (mask h frame.keys) m epoch (frozen c m (mask h frame.keys)) fb
  stable : Stream.Stable c (mask h frame.keys) m epoch fb w
  payload : Preserves q (frozen c m (mask h frame.keys))
  keys_ : Catalog c q epoch fb
  finite : ∀i,c.active i → i<epoch.tree.fresh
  again : ChildEdit.Again c m (mask h frame.keys) q epoch fb w

theorem opening (done : Finished c post b epoch x fb q frame h k w) :
    Opened post b k frame (Split.inserted c epoch x) fb q w :=
  ⟨done.caller,done.archive,done.stable,done.payload,done.keys,done.active,done.again⟩

theorem subsequent {time : ℕ} {head : Word}
    (old : Opened c m h frame (Stream.inserted c epoch rs) fb q w)
    (input_ : Stream.Input c q fb ticket head rs) (keep : Preserves frame k)
    (done : Renew.Applied M c epoch (frozen c m (mask h frame.keys)) fb ids ticket rs
      (mask h frame.keys) (mask k frame.keys) m b e' w time head) :
    Opened (atExtra c e') b k frame (Stream.actual c epoch ids ticket rs) fb q w := by
  obtain ⟨now,preserve⟩ := widen done.state
  refine ⟨keep,now,done.ready,fun _ _ rd => preserve _ _ (old.payload _ _ rd),
    done.catalog q old.keys_ (fields input_ old.payload),?_,?_⟩
  · rw [←Stream.actual_eq,Payload.tree]
    exact old.finite
  · have same : (Stream.actual c epoch ids ticket rs).tree=(Stream.inserted c epoch rs).tree :=
      by rw [←Stream.actual_eq,Payload.tree]
    rcases old.again with ⟨z,a,ready,check⟩|mounted
    · exact Or.inl ⟨z,a,ready.applied input_ done,check.extra same _⟩
    · exact Or.inr (mounted.move old.archive old.payload done.transition same)

structure Committed (M : ℕ) (c : Config) (epoch : Epoch) (q frame : Rows 6) (fb : Row)
    (ids : List ℕ) (ticket : Point→ℕ) (rs : List Sentinels.Symbolic.Report) (m b : Fleet) (e : Extras)
    (before afterM : Renew.Mem) (time : ℕ) : Prop where
  root_ : afterM.reg (Renew.high 1)=c.root
  nav : afterM.reg (Renew.high 2)=before.reg (Renew.high 2)
  edit : Opened (atExtra c e) b afterM.heap frame (Stream.actual c epoch ids ticket rs) fb q (afterM.reg (Renew.high 2))
  retained : Retained c before.heap afterM.heap
  applied : Renew.Applied M c epoch (frozen c m (mask before.heap frame.keys)) fb ids ticket rs
    (mask before.heap frame.keys) (mask afterM.heap frame.keys) m b e
    (afterM.reg (Renew.high 2)) time (before.reg (Renew.high 0))

theorem commit_runs (compareTime : NavigationCompare.clock=M) (large : 256≤c.exponent)
    (old : Opened c m before.heap frame (Stream.inserted c epoch rs) fb q (before.reg (Renew.high 2)))
    (root_ : before.reg (Renew.high 1)=c.root)
    (gone : Packet.LineStack c q (before.reg (Renew.high 3)) ids.reverse)
    (born : Stream.Input c q fb ticket (before.reg (Renew.high 0)) rs)
    (logical : Stream.Legal c epoch ids ticket rs) :
    ∃dst b e time,Feed.commit.Runs before dst (9+time) (Feed.reserved c frame before.size ids rs) ∧
      Committed M c epoch q frame fb ids ticket rs m b e before dst time := by
  obtain ⟨u,first,heap,packet,resident,nav,lines,saved⟩ := Renew.restore_runs before
  have ptr := resident.trans root_
  have state : Stream.Stable c (mask before.heap frame.keys) m (Stream.inserted c epoch rs) fb
      ((Renew.asStream u).reg (Stream.high 2)) := by rw [nav];exact old.stable
  obtain ⟨split_,dis⟩ := extracted old.keep
  have union : (Renew.asStream u).heap=mask before.heap frame.keys ∪ frame := heap.trans split_
  have stack := First.lines old.payload gone
  have reports := First.reports old.payload born
  rw [←packet] at reports
  rw [←lines] at stack
  obtain ⟨t,b,e,time,after,run,eq,apart,done⟩ := Renew.install_runs compareTime large (Renew.asStream u)
    union dis old.archive state ptr stack reports logical
  rw [packet,nav] at done
  let dst := t.extend (u.extra (R:=Stream.R+5) (K:=8))
  have last := Stream.transaction.bank_runs (u.extra (R:=Stream.R+5) (K:=8)) run
  unfold Renew.asStream at last
  rw [Store.extend_base] at last
  have both := Routine.seq_runs (Renew.high 6) first last
  have stable (j) : dst.reg (Renew.high j)=before.reg (Renew.high j) := (Renew.saved u t j).trans (saved _)
  have now : dst.heap=after ∪ frame := eq
  have local_ : mask dst.heap frame.keys=after := masked_frame now apart
  rw [←local_] at done
  have keep : Preserves frame dst.heap := by rw [now];exact First.recover apart
  refine ⟨dst,b,e,time,both.mono le_rfl ?_,(stable 1).trans root_,stable 2,?_,?_,?_⟩
  · have limit := space_le old.archive.index
    rw [mask_keys,Finset.card_sdiff_of_subset (Payload.kept old.keep)] at limit
    unfold Feed.reserved Feed.allocation Stream.maximum Store.size
    omega
  · rw [stable];exact subsequent old born keep done
  · obtain ⟨end_,sep⟩ := extracted keep
    apply Retained.covered old.archive.index dis split_ done.state.index sep end_
    exact fun i hi => done.transition.descriptors _ hi
  · rw [stable];exact done

end Adapter

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
