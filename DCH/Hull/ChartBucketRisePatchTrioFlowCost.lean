module

public import DCH.Hull.ChartBucketRisePatchTrioBridge
public import DCH.Hull.ChartBucketRisePatchPortAfter
import Mathlib.Tactic

/-! The root-split event is charged once. The remaining calls use the key clock and leave the split history available to the caller. -/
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
local notation "ExecutedRoot" => ChildEdit.Ancestor.Executed


local notation "ρ" => NavigationRoute.port
variable {before_ found : Full}

open ChildEdit.Ancestor.InPlacePort (degreeSlot)
namespace Adapter
open Renew (Cursor)
open Feed (Pins)
variable {before afterM : Renew.Mem} {row : Batch.Cell}

open Sentinels.Symbolic (endpoints)
open ChildEdit.Ancestor (Endpoint)
open ChildEdit.Ancestor.InPlacePort (Allows Current suffixBill suffixSize suffix_runs suffix_same bill)
variable {rep : Sentinels.Symbolic.Report}

def promoting (onSplit : Local) : Program :=
  .seq (lane 6) ((Renew.begin_.code (Renew.high 6)).bank width_)
    (.seq (lane 6) (promote 2) ((ChildEdit.Ancestor.InPlacePort.suffix onSplit).bank width_))

def promotionSpace (size : ℕ) (c : Config) (epoch : Epoch) (rep : Sentinels.Symbolic.Report)
    (rs : List Sentinels.Symbolic.Report) :=
  peak size c epoch rep.lo+suffixSize c (Split.inserted c epoch rep.lo) rep.hi rs

theorem history_more (M : ℕ) (c : Config) (xs ys : List ℝ) :
    clock M c ys≤clock M c (xs++ys) := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    apply ih.trans
    unfold clock;rw [List.cons_append,Maintenance.unitsHistory,add_mul]
    exact Nat.le_add_left ..

theorem promotionBill (N M : ℕ) (c : Config) (epoch : Epoch) (rep : Sentinels.Symbolic.Report)
    (rs : List Sentinels.Symbolic.Report) :
    7+1+((budget N M c epoch rep.lo+17)+1+
      suffixBill N M c (Split.inserted c epoch rep.lo) rep.hi rs)≤bill N M c epoch (rep::rs)+200 := by
  have lower : budget N M c epoch rep.lo≤
      ChildEdit.Ancestor.InPlacePort.fee N M c epoch rep.lo+160 := by
    unfold budget ChildEdit.Ancestor.InPlacePort.fee ChildEdit.Ancestor.directTime
      Seek.bound ChildEdit.Ancestor.ascentTime Rise.price
    rw [Nat.add_mul];omega
  have both := (ChildEdit.Ancestor.InPlacePort.account N M c epoch rep rs).1
  unfold ChildEdit.Ancestor.InPlacePort.debit Feed.next at both
  unfold suffixBill;omega

theorem promoted_paid (fb : Row) {n : ℕ}
    (large : 256≤c.exponent)
    (first : Charged M c post epoch rep.lo m b n (budget N M c epoch rep.lo+17))
    (rest : P.potential b' (Stream.inserted c epoch (rep::rs))≤post.potential b (Split.inserted c epoch rep.lo))
    (ids : List ℕ) (ticket : Point→ℕ) :
    ∀ᶠ η in PositiveLimit,∀p : Stream.Plan c epoch η ids ticket (rep::rs),Split.Separated p.old →
      (7+1+(n+1+suffixBill N M c (Split.inserted c epoch rep.lo) rep.hi rs))+
        P.potential b' (Stream.inserted c epoch (rep::rs))+clock M c p.past≤
        c.potential m epoch+bill N M c epoch (rep::rs)+200+clock M c (past p (endpoints (rep::rs))) := by
  have cost : Paid M c c post epoch [] rep.lo m b ids ticket (rep::rs) n
      (budget N M c epoch rep.lo+17) :=
    pay ids ticket _ large (Buckets.Continuation.id c ∅ fb) first
  filter_upwards [cost] with η estimate_
  intro p sep
  have pay_ : n+post.potential b (Split.inserted c epoch rep.lo)+clock M c p.past≤
      c.potential m epoch+(budget N M c epoch rep.lo+17)+clock M c (past p [rep.lo]) := estimate_ p sep
  have more : clock M c (past p [rep.lo])≤clock M c (past p (endpoints (rep::rs))) := by
    have split : endpoints (rep::rs)=[rep.lo]++(rep.hi::endpoints rs) := rfl
    rw [split,past,past]
    unfold values
    rw [List.map_append,List.reverse_append,List.append_assoc]
    exact history_more _ _ _ _
  have := promotionBill N M c epoch rep rs
  omega

end Adapter

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
