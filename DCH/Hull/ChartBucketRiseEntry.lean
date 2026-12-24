module

public import DCH.Hull.ChartBucketRiseClock
import Mathlib.Tactic

/-! Run an arbitrary next endpoint of a report stream while the current
root has height one. No spare slot, cache witness beyond the normal
checked image, or post-insertion logical plan is required. -/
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


theorem Finished.install (ok : Finished post P b epoch x fb source frame h k w)
    (cont : Continuation c post source source fb) (before : Retained c own h)
    (previous : ∀i,c.active i → post.active i ∧ post.page i=c.page i ∧
      post.registry.nodes.address (.head i)=c.registry.nodes.address (.head i)) :
    Finished c P b epoch x fb source frame own k w := by
  refine ⟨?_,?_,?_,ok.caller,ok.payload,?_,cont.trans ok.cont,before.trans cont ok.retained,?_,?_⟩
  · rw [←sameInserted cont];exact ok.again
  · rw [←sameInserted cont];exact ok.archive
  · rw [←sameInserted cont];exact ok.stable
  · rw [←sameInserted cont];exact ok.keys
  · rw [←sameInserted cont];exact ok.active
  · intro j live
    obtain ⟨yes,addr,back⟩ := previous _ live
    obtain ⟨now,loc,head⟩ := ok.previous _ yes
    exact ⟨now,loc.trans addr,head.trans back⟩

theorem entry_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (logical : Stream.Legal c epoch ids ticket rs)
    (old : Framed post m before_.heap frame (interim c epoch xs) fb source z a w)
    (valid : Checked post (interim c epoch xs) z) (cont : Continuation c post source source fb)
    (e : Fin 16→Word) (extra : Fin width_→Word)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x))) (query : before_.reg (ρ 22)=.ptr i)
    (page : before_.reg (ρ 20)=post.root) (side_ : before_.reg (ρ 21)=w)
    (degree_ : e 15=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃t P b' n,execute.Runs ((before_.extend e).extend extra) t n
        (peak before_.size c (interim c epoch xs) x) ∧
      t.reg (regs (slot_ 0))=P.root ∧
      Finished post P b' (interim c epoch xs) x fb source frame before_.heap t.heap (t.reg (regs (slot_ 1))) ∧
      Paid M c post P epoch xs x m b' ids ticket rs n (budget N M c (interim c epoch xs) x) := by
  have big : 256≤post.exponent := by rw [cont.exponent];exact large
  have logical' := current cont (prefix_current logical large xs)
  have key : SideAt fb post.tag source i (.key (Key.named post.tag x)) := by rw [cont.tag];exact input
  have deg : e 15=.scalar ((degree post.exponent:ℕ):ℝ) := by rw [cont.exponent];exact degree_
  obtain ⟨t,P,b',n,run,ptr,done,bill⟩ := execute_runs limit compareTime big logical'
    old.split.1 old.split.2 old.edit e extra valid.cached valid.limit key query page side_ deg
  have size : peak before_.size post (interim c epoch xs) x=peak before_.size c (interim c epoch xs) x := by
    unfold peak cap keyTime Buckets.spare
    rw [cont.exponent,cont.point,cont.tag]
  have fee : budget N M post (interim c epoch xs) x=budget N M c (interim c epoch xs) x := by
    unfold budget keyTime
    rw [cont.exponent,cont.point,cont.tag]
  rw [size] at run
  rw [fee] at bill
  exact ⟨t,P,b',n,run,ptr,done,pay ids ticket rs large cont bill⟩

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
