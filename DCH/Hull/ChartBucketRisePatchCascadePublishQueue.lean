module

public import DCH.Hull.ChartBucketRisePatchCascadePublishArchive
import Mathlib.Tactic

/-! The pending raw log and parent register are valid inputs to the history pass after reopening the directory. -/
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
structure Queued (c P : Config) (m b : Fleet) (epoch : Epoch) (x : Leaf) (fb : Row)
    (source frame own : Rows 6) (dst : Split.Log.Mem) (w : Word) : Prop where
  root : dst.reg 45=P.root
  edge : ∃p,P.root=.ptr p ∧ Held (Arena.project dst.heap) p 1 (.ptr (b p).header) ∧
    Held (Arena.project dst.heap) (b p).header 3 w
  archive : Archive P (mask dst.heap frame.keys) b (Split.staged P epoch x)
    (frozen P b (mask dst.heap frame.keys)) fb
  stable : Stream.Stable P (mask dst.heap frame.keys) b (Split.staged P epoch x) fb w
  caller : Preserves frame dst.heap
  payload : Preserves source (frozen P b (mask dst.heap frame.keys))
  keys : Catalog P source (Split.staged P epoch x) fb
  cont : Buckets.Continuation c P source source fb
  retained : Retained c own (mask dst.heap frame.keys)
  active : ∀i,P.active i → i<(Split.staged P epoch x).tree.fresh
  raw : Split.Log.Raw P.page P.tag (frozen P b (mask dst.heap frame.keys)) fb
    (dst.reg 57) (dst.reg 58) (Split.changed P epoch x).events
  potential : P.potential b epoch≤c.potential m epoch

theorem queue
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (done : Filed c post P m b b' epoch fb x height nodeX v dst frame source u.heap page hasRoot)
    (tree_ : StoredTree c m own source epoch fb ids layout_ marks height nodeX)
    (old : Archive c own m epoch (frozen c m own) fb)
    (eq : before.heap=own ∪ frame)
    (state : Staged c P epoch x dst n v₀)
    (ok : Lit post P (mask (mask v.heap frame.keys) (images post b)) fb (n+1) v₀) :
    ∃w,Queued c (reopen P v₀.1) m b' epoch x fb source frame own dst w := by
  let cfg := reopen P v₀.1
  obtain ⟨valid,w,stable,edge⟩ := archive start_ done tree_ state ok
  have book := book_after start_ done
  have cont : Buckets.Continuation c cfg source source fb := Flat.resume book.cont (fun _ _ rd => rd)
  have same : Split.staged cfg epoch x=Split.staged c epoch x := by
    unfold Split.staged;rw [show Split.changed cfg epoch x=Split.changed c epoch x from book.same]
  have present : cfg.active v₀.1 := valid.index.routing.active _ (by rw [state.root_];exact List.mem_cons_self)
  obtain ⟨row,rd,ptr,_⟩ := (valid.index.joint.fleet.slots _
    (valid.index.joint.allocated _ present)).ports
  have held : Held (Arena.project dst.heap) (P.page v₀.1) 1 (.ptr (b' (P.page v₀.1)).header) :=
    ⟨_,LeafPage.data (mask_keep _ _ _ _ rd),ptr⟩
  have amount : P.potential b' epoch≤c.potential m epoch := by
    rw [done.registry.potential];exact start_.entered.assets
  have payload_ := payload start_ done
  have caller_ : Preserves frame dst.heap := fun _ _ rd => mask_keep _ _ _ _ (done.frame_ _ _ rd)
  refine ⟨w,state.cursor,⟨_,rfl,held,edge⟩,?_,?_,caller_,payload_,?_,cont,
    retained_lines start_ done old eq,?_,?_,amount⟩
  · rw [same];exact valid
  · rw [same];exact stable
  · rw [same];exact book.keys
  · rw [same];exact state.limit
  · rw [show Split.changed (reopen P v₀.1) epoch x=Split.changed c epoch x from book.same,
      events_eq x c tree_.ready.root_]
    exact done.raw

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
