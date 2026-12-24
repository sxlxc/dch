module

public import DCH.Hull.ChartBucketRisePrefix
public import DCH.IntervalTree.SplitHistory
import Mathlib.Tactic

/-! Price the physical reassignment walk by the increment of the paper's
endpoint history. This uses the same entry plan at every prefix. -/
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


def clock (M : ℕ) (c : Config) (past : List ℝ) :=
  unitsHistory (degree c.exponent) (chunkSize c.exponent) (blockCap c.exponent) past*Split.rate M c

def past (p : Stream.Plan c epoch η ids ticket rs) (xs : List Leaf) :=
  (values c η xs).reverse++p.past

theorem track (large : 256≤c.exponent) (p : Stream.Plan c epoch η ids ticket rs) (xs : List Leaf) :
    (stageOf p xs).endpoints=(Addressed.run (degree c.exponent) (past p xs)).ret :=
  Stream.keys_track (epoch_parameters large).1 p.hp p.old.state.decoder p.old.state.shadow
    p.old.state.sound p.old.state.pool p.old.state.scope p.past (values c η xs) p.track

theorem clock_step (M : ℕ) (large : 256≤c.exponent) (p : Stream.Plan c epoch η ids ticket rs)
    (cont : Continuation c post q q' fb) (x : Leaf)
    (v : Packet.Catalog post (interim c epoch xs) η)
    (bl : v.state.blocks=p.old.state.blocks) (sh : v.state.shadow=stageOf p xs) :
    let es := (Addressed.add (degree post.exponent) (x.value post.tag η) v.state.shadow.endpoints).ret.2
    (es.map (Split.weight v)).sum*Split.rate M post+clock M c (past p xs)≤clock M c (past p (xs++[x])) := by
  have fees := List.sum_le_sum
    (l:=(Addressed.add (degree c.exponent) (x.value c.tag η) (stageOf p xs).endpoints).ret.2)
    (f:=splitUnits (degree c.exponent) (chunkSize c.exponent) p.old.state.blocks.card
      (RootAddr (stageOf p xs).endpoints.root))
    (g:=splitUnits (degree c.exponent) (chunkSize c.exponent) (blockCap c.exponent)
      (RootAddr (stageOf p xs).endpoints.root)) (fun e _ => by
        unfold splitUnits;split_ifs
        · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ p.old.state.few) _
        · rfl)
  have push : past p (xs++[x])=x.value c.tag η::past p xs := by simp [past,values]
  have rate : Split.rate M post=Split.rate M c := by unfold Split.rate;rw [cont.exponent]
  dsimp only
  unfold Split.weight clock
  rw [cont.exponent,cont.tag,bl,sh,rate,push,unitsHistory,←track large p xs,add_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ fees) _

def Paid (M : ℕ) (c post P : Config) (epoch : Epoch) (xs : List Leaf) (x : Leaf) (m b : Fleet)
    (ids : List ℕ) (ticket : Point→ℕ) (rs : List Sentinels.Symbolic.Report) (time fee : ℕ) :=
  ∀ᶠ η in PositiveLimit,∀p : Stream.Plan c epoch η ids ticket rs,Split.Separated p.old →
    time+P.potential b (interim c epoch (xs++[x]))+clock M c (past p xs)≤
      post.potential m (interim c epoch xs)+fee+clock M c (past p (xs++[x]))

theorem snoc (c : Config) (epoch : Epoch) (xs : List Leaf) (x : Leaf) :
    interim c epoch (xs++[x])=Split.inserted c (interim c epoch xs) x := by
  induction xs generalizing epoch with
  | nil => rfl
  | cons a xs ih => exact ih (Split.inserted c epoch a)

theorem pay {time fee : ℕ} (ids : List ℕ) (ticket : Point→ℕ) (rs : List Sentinels.Symbolic.Report)
    (large : 256≤c.exponent) (cont : Continuation c post q q' fb)
    (bill : Charged M post P (interim c epoch xs) x m b time fee) :
    Paid M c post P epoch xs x m b ids ticket rs time fee := by
  filter_upwards [bill,projected c epoch ids ticket rs xs] with η price eq
  intro p sep
  obtain ⟨u,blocks,shadow⟩ := catalog p large (eq p)
  obtain ⟨v,bl,sh⟩ := carry cont u
  have enough : Split.Separated v := by unfold Split.Separated;rw [bl,blocks];exact sep
  have bound := price v enough
  have delta := clock_step M large p cont x v (bl.trans blocks) (sh.trans shadow)
  rw [snoc,←sameInserted cont]
  dsimp only at bound delta
  omega

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
