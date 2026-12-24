module

public import DCH.Hull.ChartBucketRisePatchEndpointFit
import Mathlib.Tactic

/-! A complete costed endpoint call, including duplicate detection, at every positive height whenever no child overflows. -/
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


namespace Ancestor
open Carry (Tip Tier Shelf Agree namedStore namedFocus Element)
open NavigationRepairFocus (prior following)
variable {height : ℕ} {parent : Tier (height+2)} {nodeX : Tier (height+1)}
    {page : ℕ→ℕ} {T L R : Layout}

variable {N M : ℕ} {rs : List Sentinels.Symbolic.Report} {ticket : Point→ℕ}
    {ids : Finset ℕ} {layout_ : ℕ→Layout} {marks : ℕ→ℕ}
    {before : Seek.Full} {extra : Fin 16→Word} {dst' : Up.Wide}
local notation "ξ" => NavigationRoute.port
open Perturb Filter

/-- This pure test describes the cases covered by the non-splitting return path. -/
def Fits (c : Config) (epoch : Epoch) (x : Leaf) :=
  ∀height t,epoch.tree.root=.live (height+1) t →
    order c x (height+1) t=.eq ∨ (bottom c x height t).2.arity<2*degree c.exponent

theorem Endpoint.runs
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (old : Endpoint c m before.heap frame epoch fb source w)
    (logical : Packet.Current c epoch) (x : Leaf) (fit_ : Fits c epoch x)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (query : before.reg (ξ 22)=.ptr i) (atNode : before.reg (ξ 20)=c.root)
    (side : before.reg (ξ 21)=w) (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (positive : 0<degree c.exponent) (extra : Fin 16→Word) (onSplit : Local) :
    ∃dst post b next_,(routed onSplit).Runs (before.extend extra) dst
        (directTime N M c epoch x) (peak before c epoch x) ∧
      Executed c post b epoch x fb source frame before.heap dst.heap next_ ∧
      post.root=c.root ∧ post.potential b (Split.inserted c epoch x)≤c.potential m epoch := by
  obtain ⟨height,t,ids,layout_,marks,tree_,cover⟩ := old.pages
  obtain ⟨eq,dis⟩ := extracted old.keep
  rcases tree_.loop_runs limit compareTime before extra eq dis old.archive old.stable logical
    old.payload old.keys_ x input query atNode side degree_ positive onSplit with
    ⟨dst,go,⟨hit,same⟩|insert_⟩|⟨full,_,_,branch⟩
  · exact ⟨dst,c,m,w,go,hit.executed old tree_ cover same,rfl,hit.2.2.2.2.2.le⟩
  · obtain ⟨post,b,next_,answer⟩ := insert_.executed old tree_ cover degree_
    exact ⟨dst,post,b,next_,go,answer⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,start_,_⟩ := branch
    exact False.elim ((fit_ _ _ tree_.ready.root_).elim start_.entered.lessOrGreater (Nat.not_lt.mpr full))

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
