module

public import DCH.Hull.ChartBucketRiseRound
public import DCH.Hull.ChartBucketRenewRecover
import Mathlib.Tactic

/-! Re-establish the represented chart after the cascade with exactly the
caller's frame withheld. The returned transition also protects all old
descriptor words. -/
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


theorem recover (old : Archive c (mask h frame.keys) m (Split.staged c epoch x) q fb)
    (ready : Stream.Stable c (mask h frame.keys) m (Split.staged c epoch x) fb w)
    (saved : Preserves frame h) (done : Split.Log.Returned c epoch x q fb w h k m b) :
    Preserves frame k ∧ Retained c h k ∧
    Split.Log.Returned c epoch x q fb w (mask h frame.keys) (mask k frame.keys) m b := by
  obtain ⟨before,dis⟩ := extracted saved
  have keep : Preserves frame k := fun j _ rd =>
    (done.step.foreign old.index.joint.live before dis j (Finmap.mem_of_lookup_eq_some rd)).1.trans rd
  obtain ⟨later,apart⟩ := extracted keep
  have step := done.step.restrict old.index.joint.live before dis later apart
  have installed := Split.Log.released old done.archive step
  refine ⟨keep,fun i hi => done.step.descriptors _ hi,installed,step,Split.stable ready step rfl,?_⟩
  have space := done.space
  conv_lhs at space => rw [later,First.room installed apart]
  conv_rhs at space => rw [before,First.room old dis]
  omega

theorem installedCatalog (pub : Published c m epoch x fb source frame src ev) :
    Catalog c source (Split.inserted c epoch x) fb := by
  rw [←Split.inserted_eq,pub.actual,List.reverse_singleton]
  have facts := Split.facts pub.archive.index ev
  exact fun i live => pub.keys _ (facts.canonical i live)

structure Finished (c post : Config) (b : Fleet) (epoch : Epoch) (x : Leaf) (fb : Row)
    (source frame h k : Rows 6) (w : Word) : Prop where
  again : ChildEdit.Again post b (mask k frame.keys) source (Split.inserted c epoch x) fb w
  archive : Archive post (mask k frame.keys) b (Split.inserted c epoch x)
    (frozen post b (mask k frame.keys)) fb
  stable : Stream.Stable post (mask k frame.keys) b (Split.inserted c epoch x) fb w
  caller : Preserves frame k
  payload : Preserves source (frozen post b (mask k frame.keys))
  keys : Catalog post source (Split.inserted c epoch x) fb
  cont : Continuation c post source source fb
  retained : Retained c h k
  active : ∀i,post.active i → i<(Split.inserted c epoch x).tree.fresh
  previous : ∀i,c.active i → post.active i ∧ post.page i=c.page i ∧
      post.registry.nodes.address (.head i)=c.registry.nodes.address (.head i)

theorem sameInserted (cont : Continuation c post q q' fb) (epoch : Epoch) (x : Leaf) :
    Split.inserted post epoch x=Split.inserted c epoch x := by
  unfold Split.inserted
  rw [cont.tag,cont.point,cont.exponent]

theorem finalize (made : PreparedEvent c post m b epoch x fb source frame h src ev)
    (done : Split.Log.Returned post epoch x (frozen post b (mask src.heap frame.keys)) fb
      (src.reg 1) src.heap k b b') :
    Finished c post b' epoch x fb source frame h k (src.reg 1) := by
  have pub := made.published
  obtain ⟨keep,labels,own_⟩ := recover pub.archive pub.stable pub.caller done
  obtain ⟨out,still⟩ := widen own_.archive
  refine ⟨?_,?_,?_,keep,fun _ _ rd => still _ _ (pub.payload _ _ rd),?_,made.cont,
    made.retained.trans made.cont labels,?_,made.previous⟩
  · rw [←sameInserted made.cont]
    exact Or.inr (made.mounted.move (e':=post.extra) (out:=Split.inserted post epoch x)
      pub.archive pub.payload own_.step rfl)
  · rw [←sameInserted made.cont];exact out
  · rw [←sameInserted made.cont];exact own_.hierarchy
  · rw [←sameInserted made.cont];exact installedCatalog pub
  · rw [←sameInserted made.cont]
    change ∀i,post.active i → i<(Split.staged post epoch x).tree.fresh
    rw [pub.allocation];exact made.active

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
