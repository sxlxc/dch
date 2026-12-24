module

public import DCH.Hull.ChartBucketRisePatchFitUp
import Mathlib.Tactic

/-! Reconcile the cache, identities, and physical return of the complete no-split insertion. -/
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

open Patch (Shell Ports Mutation Foot Pin)
open HierarchySeekMachine.Headers (Managed)
open HierarchySeekMachine (frameRow)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept)
open Carry (location)
open scoped Classical

variable {f_ : Shell} {pin_ pin' : Ports} {A' R₀ : Finset ℕ} {stack : List Record}
    {ptr tail : Word} {base heap : Rows 4} {cursor : Word}
    {src_ : Item ℕ → Ports → ℕ → Prop} {slots : ℕ→ℕ} {elem : Item ℕ}

local notation "paths" => Seek.frames

variable {trash : List ℕ} {frame_ : Record}

open Carry (key growth grow fixPage cost)
variable {child_ : Tier (height+1)} {first : ℕ}

variable {changed_ remaining above : Finset ℕ}

open Merger.Physical.BridgeCode (set assign)
open HierarchySeekMachine (flagWord)
variable {n₀ : ℕ} {origin updated : Tier (n₀+1)} {finalTree : Tier (height+1)}

variable {final_ : Finset ℕ} {marker_ : ℕ}

variable {before mid afterW : Seek.Full} {extra : Fin 16→Word} {ids : Finset ℕ} {layout_ : ℕ→Layout}
local notation "ξ" => NavigationRoute.port
open Registry.Native (fresh fresh_free)

open NavigationPublishSplit (Published available)
open NavigationSpliceRepack (localized projectedCore hide projected no_alias)
open NavigationChildren (start)
open PageEditMachine (Ref)

variable {cut : Finset ℕ}

variable {N M : ℕ}

variable {stop dst' : Up.Wide}

variable {barrier slice : Finset ℕ}

variable {r' : Splice} {B : Finset ℕ}

open Sentinels.Symbolic (nodes powers)
variable {α : Type} {g₀ g₁ : ℕ → Sentinels.Symbolic.Site} {tX : Tier n} {yT : Tier (height+1)}
    {ok_ pred_ : Tier n → Prop} {qX : Sentinels.Symbolic.Page (Tier n)}
namespace SymbolicPath

structure Clean (epoch : Epoch) (n : ℕ) (t : Tier (n+1)) : Prop where
  cached : Cached epoch.tree.extents (n+1) t
  unique : (nodes (n+1) t).Nodup
  fresh : epoch.tree.fresh+1∉nodes (n+1) t

theorem Clean.down (x : Leaf) (c : Config) (clean : Clean epoch (height+1) parent) :
    Clean epoch height (Carry.child c x (height+1) parent) := by
  have cached := clean.cached
  rw [Cached] at cached
  have st := (retrace (powers c.tag) x cached.2 []).1
  obtain ⟨_,perm,_⟩ := contexts_nodes c x (parent:=parent) cached.2 (Carry.child c x (height+1) parent)
  exact ⟨st,(List.nodup_cons.mp (perm.nodup_iff.mp clean.unique)).2.of_append_left,fun hit =>
    clean.fresh (perm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ hit)))⟩

theorem unwind
    (trace : Restored c m fb k source first layout_ x n₀ origin updated height nodeX yT)
    (clean : Clean epoch height nodeX) :
    Clean epoch n₀ origin ∧ (Updated c epoch x n₀ origin updated → Updated c epoch x height nodeX yT) := by
  induction trace with
  | root => exact ⟨clean,id⟩
  | up _ _ _ _ ih =>
    obtain ⟨state,resume⟩ := ih clean
    exact ⟨state.down x c,fun step => resume (step.upper state.cached state.unique state.fresh)⟩

theorem Updated.resultCache (change_ : Updated c epoch x height nodeX yT)
    (root_ : epoch.tree.root=.live (height+1) nodeX) :
    Cached (Split.inserted c epoch x).tree.extents (height+1) yT := by
  have hit := change_.single epoch.tree.fresh
  unfold growth Carry.grow at hit
  simp only [(change_.single.symbolic root_).staged,Split.staged,Split.changed,Sentinels.Symbolic.put,root_,hit]
  exact change_.valid epoch.tree.fresh

structure Snapshot (post : Config) (epoch out : Epoch) (height : ℕ) (y : Tier (height+1)) : Prop where
  root_ : out.tree.root=.live (height+1) y
  cached : Cached out.tree.extents (height+1) y
  names : out.tree.root.nodes.Perm ((epoch.tree.fresh+1)::epoch.tree.root.nodes)
  unique : out.tree.root.nodes.Nodup
  limit : ∀i,post.active i → i<out.tree.fresh

theorem snapshot
    (made : FitReturn c post m b own frame source epoch fb height nodeX yT layout_ x before mid r u dst remaining)
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (logical : Packet.Current c epoch) :
    Snapshot post epoch (Split.inserted c epoch x) height yT := by
  obtain ⟨_,_,_,_,_,_,_,edit,_,_,walk⟩ := made.restored
  have dec : order c x 1 (bottom c x height nodeX)=order c x (height+1) nodeX := by
    rw [order_aim c x 1,order_aim c x (height+1),start_.returned.focus];rfl
  have unused : epoch.tree.fresh+1∉epoch.tree.root.nodes :=
    fun h => Nat.not_lt_of_ge (Nat.le_succ _) (older_node logical _ h)
  have before_ : Clean epoch height nodeX :=
    ⟨state.layers.cached,by simpa only [state.root_,Sentinels.Symbolic.Root.nodes] using unique logical,
      by simpa only [state.root_,Sentinels.Symbolic.Root.nodes] using unused⟩
  obtain ⟨_,_,_,_,_,_,_,built⟩ := edit.made
  have result := (unwind walk before_).2
    (bottom_updated start_.checked start_.writable.active edit.room built.outcome dec start_.entered.lessOrGreater)
  have info := result.single.symbolic state.root_
  have names : (Split.inserted c epoch x).tree.root.nodes.Perm
      ((epoch.tree.fresh+1)::epoch.tree.root.nodes) := by
    rw [info.root_,state.root_];exact result.names
  refine ⟨info.root_,result.resultCache state.root_,names,
    names.nodup_iff.mpr (List.nodup_cons.mpr ⟨unused,unique logical⟩),?_⟩
  intro j hj
  rw [info.fresh_]
  rcases (start_.stage.g.active j).mp hj with rfl|prior_
  · exact Nat.lt_succ_self _
  · exact Nat.lt_of_lt_of_le (state.limit _ prior_) (by omega)

end SymbolicPath

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
