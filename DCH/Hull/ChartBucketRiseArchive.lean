module

public import DCH.Hull.ChartBucketRiseLimits
import Mathlib.Tactic

/-! The registered split and root now represent the symbolic staged
state, immediately before the single bucket evacuation. -/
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

variable {names : Names}

namespace Installed
variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)
include all_


theorem archive (cached : Cached epoch.tree.extents 1 z)
    (full : 2*degree c.exponent≤z.2.arity) (pos : 0<degree c.exponent) :
    let own := mask dst.heap frame.keys
    let next : Epoch := {epoch with tree := target epoch z x l k'}
    ∃s lo hi,Upper P b' (mask own (images P b')) fb epoch.tree.fresh
        (z.1,l) (epoch.tree.fresh+2,k') (flags a r epoch) (offsets z names.low names.high) s lo hi ∧
      Archive P own b' next (frozen P b' own) fb ∧ Stream.Stable P own b' next fb (.ptr s) := by
  let own := mask dst.heap frame.keys
  let next : Epoch := {epoch with tree := target epoch z x l k'}
  obtain ⟨s,lo,hi,data,at_,ready⟩ := all_.full cached full pos
  have safe := closed at_.joint all_.public_
  have cat : Catalog post source epoch fb := all_.st.keys_
  have keys := (all_.ln.catalog cat).mono all_.payload
  refine ⟨s,lo,hi,data,⟨at_,all_.st.old.dense,?_,mask_keep _ _,?_,keys,?_⟩,ready⟩
  · rw [all_.ln.tag]
    exact all_.st.old.fallback
  · rw [frozen,mask_keys];exact Finset.sdiff_disjoint
  · intro i active
    change Enrol.Extent P.tag own (frozen P b' own) fb (b' (P.page i)).header
      ((target epoch z x l k').extents i)
    unfold target
    dsimp only
    by_cases root : i=epoch.tree.fresh
    · rw [root,Function.update_self]
      exact restore_extent (c:=P) (m:=b') (data.site safe)
    rw [Function.update_of_ne root]
    by_cases sibling : i=epoch.tree.fresh+2
    · rw [sibling,Function.update_self]
      obtain ⟨_,_,right⟩ := data.right
      exact restore_extent (c:=P) (m:=b') (right.site safe)
    rw [Function.update_of_ne sibling]
    change Enrol.Extent _ _ _ _ _ (Function.update (terminal epoch x).tree.extents z.1
      (Sentinels.Symbolic.self 1 (z.1,l)) i)
    by_cases left : i=z.1
    · rw [left,Function.update_self]
      obtain ⟨_,_,one⟩ := data.left
      exact restore_extent (c:=P) (m:=b') (one.site safe)
    rw [Function.update_of_ne left]
    have prior := (((all_.live i).mp active).resolve_left root).resolve_left sibling
    obtain ⟨y,n,rfl,seat,eq⟩ := all_.guarded.term i prior left
    rw [eq]
    exact all_.leaf seat

theorem staged (root_ : epoch.tree.root=.live 1 z) (cached : Cached epoch.tree.extents 1 z)
    (fresh : (site c x z).entry.data.1≠epoch.tree.fresh+1)
    (dec : order c x 1 z=o) (miss : o≠.eq) (rate : post.exponent=c.exponent) :
    Split.staged P epoch x={epoch with tree := target epoch z x l k'} ∧
      (Split.changed P epoch x).events=[event epoch z epoch.tree.fresh l k'] := by
  have result := states root_ cached fresh all_.ln.earlier dec miss all_.made.outcome
  unfold Split.staged Split.changed at result ⊢
  rw [all_.ln.tag,all_.st.g.tag,(all_.ln.continuation source).exponent,rate]
  exact result

end Installed
end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
