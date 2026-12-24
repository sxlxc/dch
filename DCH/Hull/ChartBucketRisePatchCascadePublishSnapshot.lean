module

public import DCH.Hull.ChartBucketRisePatchCascadePublishBook
import Mathlib.Tactic

/-! The heap root names the exact result of put. Every registered page occurs in the staged tree. -/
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


namespace Cascade
variable {lhs rhs : Tier (height+1)} {de : ℕ}
open Carry (Args)
open NavigationOverflow (sequence newCells)
open NavigationRepairFocus (prior following)
local notation "Entries" => Sentinels.Symbolic.RecordKeys.Store ℕ


namespace Publish
open Sentinels.Symbolic (nodes powers self writeRoots publish)
open SymbolicPath (cache_map contexts well_map cluster cluster_middle)
variable {n : ℕ} {t : Tier n} {v₀ : Tier (n+1)}
  {G H : Tier n → Prop} {g₀ g₁ : ℕ→Sentinels.Symbolic.Site}
  {gr : Carry.Results n} {rows : List ℕ}
  {shelf : Sentinels.Symbolic.Store (Tier n)}

variable {batch : Sentinels.Symbolic.Batch n} {wr : List Sentinels.Symbolic.Site}
    {fresh_ addr : ℕ} {valid : List ℕ}

variable {hasRoot : Bool} {requested : List ℕ} {marks : ℕ→ℕ}

structure Staged (c P : Config) (epoch : Epoch) (x : Leaf) (dst : Split.Log.Mem)
    (n : ℕ) (t : Tier (n+1)) : Prop where
  root_ : (Split.staged c epoch x).tree.root=.live (n+1) t
  cursor : dst.reg 45=.ptr (P.page t.1)
  cache : Cached (Split.staged c epoch x).tree.extents (n+1) t
  unique : (nodes (n+1) t).Nodup
  covers : ∀i,P.active i → i∈nodes (n+1) t
  limit : ∀i,P.active i → i<(Split.staged c epoch x).tree.fresh

theorem events_eq (x : Leaf) (c : Config)
    (root_ : epoch.tree.root=.live (height+1) nodeX) :
    (Split.changed c epoch x).events=logs c epoch x height nodeX := by
  simp only [Split.changed,Sentinels.Symbolic.put,root_]
  rfl

theorem snapshot
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (done : Filed c post P m b b' epoch fb x height nodeX v dst frame source u.heap page hasRoot)
    (tree_ : StoredTree c m own source epoch fb ids layout_ marks height nodeX)
    (large : 256≤c.exponent)
    (logical : Packet.Current c epoch) :
    ∃n t,Staged c P epoch x dst n t := by
  let out := Split.staged c epoch x
  have state := tree_.ready
  have after_ := alive state.root_ start_.entered.lessOrGreater large logical
  have original : ∀j,post.active j → j∈out.tree.root.nodes := by
    intro j hj
    rcases (start_.stage.g.active _).mp hj with rfl|hit
    · exact after_.terminal
    exact after_.old _ (tree_.active _ hit)
  have handles : ∀j∈siblings (logs c epoch x height nodeX),j∈out.tree.root.nodes := by
    intro j hj
    obtain ⟨ev,hit,rfl⟩ := List.mem_map.mp hj
    rw [←events_eq x c state.root_] at hit
    exact Split.Log.event_nodes large x logical ev hit _ (by simp)
  have close {n} {t : Tier (n+1)} (eq : out.tree.root=.live (n+1) t)
      (cursor : dst.reg 45=.ptr (P.page t.1))
      (cover : ∀j,P.active j → j∈out.tree.root.nodes) : Staged c P epoch x dst n t := by
    refine ⟨eq,cursor,root_cached state.root_ state.layers.cached logical eq,?_,?_,
      fun _ hit => after_.limit _ (cover _ hit)⟩
    · have fresh_ : out.tree.root.nodes.Nodup := after_.unique
      rw [eq] at fresh_
      exact fresh_
    · rw [eq] at cover
      exact cover
  cases hasRoot with
  | false =>
    obtain ⟨y,single,keep,addr⟩ := done.staged.outcome
    have eq : out.tree.root=.live (height+1) y := by
      simp only [out,Split.staged,Split.changed,Sentinels.Symbolic.put,state.root_]
      unfold growth grow at single
      rw [single]
    refine ⟨_,y,close eq ?_ ?_⟩
    · rw [done.address,addr,keep]
      have hit := state.layers.active
      have mem := (start_.stage.g.active _).mpr (Or.inr hit)
      rw [done.registry.previous _ mem,start_.stage.g.address _ hit,
        done.staged.old.agree _ (state.limit _ hit)]
    exact fun j hj => ((done.registry.active _).mp hj).elim (handles j) (original j)
  | true =>
    obtain ⟨l,r,_,_,_,_,_,_,pair,built⟩ := done.staged.outcome
    let t := Sentinels.Symbolic.pair epoch.tree.fresh l r
    have eq : out.tree.root=.live (height+2) t := by
      simp only [out,Split.staged,Split.changed,Sentinels.Symbolic.put,state.root_]
      unfold growth grow at pair
      rw [pair]
    refine ⟨_,t,close eq ?_ ?_⟩
    · rw [done.address,built.ptr]
      exact congrArg Word.ptr (done.registry.address _ List.mem_cons_self).symm
    intro j hj
    rcases (done.registry.active _).mp hj with mem|prior_
    · rcases List.mem_cons.mp mem with rfl|tail
      · rw [eq];exact List.mem_cons_self
      exact handles _ tail
    exact original _ prior_

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
