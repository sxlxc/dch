module

public import DCH.Hull.ChartBucketRisePatchTrioAssigned
public import DCH.Hull.ChartBucketRiseCommit
import Mathlib.Tactic

/-! A command boundary for the mutable hierarchy. The protected rows survive secondary updates. -/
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

/-- All state needed by a subsequent lookup and physical edit, at arbitrary height. -/
structure Endpoint (c : Config) (m : Fleet) (h frame : Rows 6) (epoch : Epoch) (fb : Row)
    (q : Rows 6) (w : Word) : Prop where
  keep : Preserves frame h
  archive : Archive c (mask h frame.keys) m epoch (frozen c m (mask h frame.keys)) fb
  stable : Stream.Stable c (mask h frame.keys) m epoch fb w
  payload : Preserves q (frozen c m (mask h frame.keys))
  keys_ : Catalog c q epoch fb
  edge : ∃p∈c.pages,c.root=.ptr p ∧ ∃row,(mask h frame.keys).lookup (m p).header=some row ∧ row 3=w
  pages : ∃height t ids layout_ marks,
    StoredTree c m (mask h frame.keys) q epoch fb ids layout_ marks height t ∧ Assigned ids height t

theorem Endpoint.finite (old : Endpoint c m h frame epoch fb q w) :
    ∀i,c.active i → i<epoch.tree.fresh := by
  obtain ⟨_,_,_,_,_,state,_⟩ := old.pages
  exact state.ready.limit

theorem Endpoint.renew {time : ℕ} {head : Word} {gone : List ℕ}
    (old : Endpoint c m h frame (Stream.inserted c epoch rs) fb q w)
    (input_ : Stream.Input c q fb ticket head rs) (keep : Preserves frame k)
    (done : Renew.Applied M c epoch (frozen c m (mask h frame.keys)) fb gone ticket rs
      (mask h frame.keys) (mask k frame.keys) m b e' w time head) :
    Endpoint (atExtra c e') b k frame (Stream.actual c epoch gone ticket rs) fb q w := by
  obtain ⟨now,preserve⟩ := widen done.state
  refine ⟨keep,now,done.ready,fun _ _ rd => preserve _ _ (old.payload _ _ rd),
    done.catalog q old.keys_ (fields input_ old.payload),?_,?_⟩
  · obtain ⟨p,mem,eq,row,rd,ptr⟩ := old.edge
    obtain ⟨new,hit,_⟩ := (done.transition.joint.fleet.slots _ mem).header
    have kept := done.transition.extents _ mem
    rw [done.transition.headers] at hit
    rw [hit,rd] at kept
    refine ⟨p,mem,eq,new,?_,(congrArg Prod.fst (Option.some.inj kept)).trans ptr⟩
    rw [done.transition.headers];exact hit
  have same : (Stream.actual c epoch gone ticket rs).tree=(Stream.inserted c epoch rs).tree :=
    by rw [←Stream.actual_eq,Payload.tree]
  obtain ⟨n,t,addresses,directories,pins,tree_,cover⟩ := old.pages
  exact ⟨n,t,addresses,directories,pins,(tree_.renew old.archive
    done.transition (cover.housed tree_.ready.layers) old.payload same).1,cover⟩

/-- The original owner pointers and all stable locators remain usable by the command stream. -/
structure Executed (c post : Config) (b : Fleet) (epoch : Epoch) (x : Leaf) (fb : Row)
    (source frame h k : Rows 6) (w : Word) : Prop where
  endpoint : Endpoint post b k frame (Split.inserted c epoch x) fb source w
  cont : Buckets.Continuation c post source source fb
  retained : Retained c h k
  previous : ∀i,c.active i → post.active i ∧ post.page i=c.page i ∧
      post.registry.nodes.address (.head i)=c.registry.nodes.address (.head i)

theorem Executed.charge {time : ℕ}
    (assets : post.potential b (Split.inserted c epoch x)≤c.potential m epoch) :
    Charged M c post epoch x m b time time := by
  filter_upwards [] with η
  intro plan sep
  dsimp only
  omega

/-- A physically checked equality search returns the original representation and page layout. -/
theorem Exact.executed
    (hit : Exact c m (mask h frame.keys) frame source epoch fb height nodeX ids layout_ x w dst')
    (old : Endpoint c m h frame epoch fb source w)
    (tree_ : StoredTree c m (mask h frame.keys) source epoch fb ids layout_ marks height nodeX)
    (cover : Assigned ids height nodeX)
    (same : StoredTree c m (mask h frame.keys) source (Split.inserted c epoch x) fb ids layout_ marks height nodeX) :
    Executed c c m epoch x fb source frame h dst'.heap w := by
  obtain ⟨exact_,eq,archive,stable,_,_⟩ := hit
  have heap : dst'.heap=h := eq.trans (extracted old.keep).1.symm
  rw [heap]
  refine ⟨⟨old.keep,archive,stable,old.payload,?_,old.edge,height,nodeX,ids,layout_,marks,same,cover⟩,
    Buckets.Continuation.id ..,fun _ _ => rfl,fun _ live => ⟨live,rfl,rfl⟩⟩
  rw [Seek.inserted_hit tree_.ready.root_ tree_.ready.layers.cached exact_]
  exact old.keys_

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
