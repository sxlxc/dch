module

public import DCH.Hull.ChartBucketRiseWell
import Mathlib.Tactic

/-! Discharge the cache and live-name obligations for the two child
subtrees. Fresh identifiers are distinct from all retained terminal
names, including the new root and the newly installed sibling. -/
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

namespace ChildEdit
variable {names : Names} {g : ℕ} {a' : Layout}
open Incremental.ResidentBase (emptyImage)


open Sentinels.Symbolic (powers)

theorem checks (tab : Table c h source fb z a) (valid : Cached epoch.tree.extents 1 z)
    (finite : ∀i,c.active i → i<epoch.tree.fresh) (older : z.1<epoch.tree.fresh)
    (full : 2*degree c.exponent≤z.2.arity) (result : fixed c epoch x z o=.two l k')
    (bound : ∀i,P.active i → i<epoch.tree.fresh+3) :
    let later : Epoch := {epoch with tree:=target epoch z x l k'}
    Checked P later (z.1,l) ∧ Checked P later (epoch.tree.fresh+2,k') := by
  let later : Epoch := {epoch with tree:=target epoch z x l k'}
  let ok := fun y => ChildOK later z.1 y ∧ ChildOK later (epoch.tree.fresh+2) y
  have old : Well 0 ok z.2.dir := by
    apply (live_cells tab valid finite).weaken
    intro y prior
    obtain ⟨cache,off,lt⟩ := prior
    have hit : Cached later.tree.extents 0 y := by
      change Function.update _ epoch.tree.fresh _ y.1=_
      rw [Function.update_of_ne lt.ne,Function.update_of_ne (show y.1≠epoch.tree.fresh+2 by omega)]
      change Function.update _ z.1 _ y.1=_
      rw [Function.update_of_ne off]
      change Function.update epoch.tree.extents (epoch.tree.fresh+1) _ y.1=_
      rw [Function.update_of_ne (show y.1≠epoch.tree.fresh+1 by omega)]
      exact cache
    have le : y.1≤later.tree.fresh := by change y.1≤epoch.tree.fresh+3;omega
    exact ⟨⟨hit,off,le⟩,hit,by omega,le⟩
  have prev := (retrace (powers c.tag) x old []).1
  have added : ok (epoch.tree.fresh+1,x) := by
    have hit : Cached later.tree.extents 0 (epoch.tree.fresh+1,x) := by
      change Function.update _ epoch.tree.fresh _ (epoch.tree.fresh+1)=_
      rw [Function.update_of_ne (show epoch.tree.fresh+1≠epoch.tree.fresh by omega),
        Function.update_of_ne (show epoch.tree.fresh+1≠epoch.tree.fresh+2 by omega)]
      change Function.update _ z.1 _ (epoch.tree.fresh+1)=_
      rw [Function.update_of_ne (show epoch.tree.fresh+1≠z.1 by omega)]
      exact Function.update_self ..
    have le : epoch.tree.fresh+1≤later.tree.fresh := by change _≤epoch.tree.fresh+3;omega
    exact ⟨⟨hit,by change epoch.tree.fresh+1≠z.1;omega,le⟩,hit,
      by change epoch.tree.fresh+1≠epoch.tree.fresh+2;omega,le⟩
  have left : ok (one epoch c x z o) := by unfold one;split <;> assumption
  have right : ok (two epoch c x z o) := by unfold two;split <;> assumption
  obtain ⟨lower,upper⟩ := cut old left right full result
  refine ⟨⟨?_,lower.weaken (fun _ hy => hy.1),bound⟩,?_,upper.weaken (fun _ hy => hy.2),bound⟩
  · change Function.update _ epoch.tree.fresh _ z.1=_
    rw [Function.update_of_ne older.ne,Function.update_of_ne (show z.1≠epoch.tree.fresh+2 by omega)]
    exact Function.update_self ..
  · change Function.update _ epoch.tree.fresh _ (epoch.tree.fresh+2)=_
    rw [Function.update_of_ne (show epoch.tree.fresh+2≠epoch.tree.fresh by omega)]
    exact Function.update_self ..

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
