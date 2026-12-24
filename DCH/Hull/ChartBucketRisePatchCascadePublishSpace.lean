module

public import DCH.Hull.ChartBucketRisePatchCascadePublishExecute
import Mathlib.Tactic

/-! Space after admitting the terminal and the sibling pages. The fleet reservation is carried additively across insertions. -/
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
theorem same_reserve
    (live : c.area m⊆h.keys) (seen : c.area m⊆k.keys) :
    c.space h m+k.keys.card=c.space k m+h.keys.card := by
  have one := Finset.card_sdiff_add_card_eq_card live
  have two := Finset.card_sdiff_add_card_eq_card seen
  unfold Config.space BucketMemory.Native.overhead Config.area at *
  omega

theorem tail_space
    (add : Admissions epoch page post b h requested P b' k) :
    P.space k b'+h.keys.card≤post.space h b+k.keys.card+6*requested.length := by
  have live : h.keys⊆k.keys := by
    have keep := add.project ∅
    rw [mask_empty,mask_empty] at keep
    have sub := PageSeekMachine.kept_keys keep
    rwa [Arena.project_keys,Arena.project_keys] at sub
  have le := Finset.card_le_card live
  have charge_ := add.space
  omega

theorem stage_space
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (done : Filed c post P m b b' epoch fb x height nodeX v dst frame source u.heap page hasRoot)
    (eq : before.heap=own ∪ frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (tree_ : StoredTree c m own source epoch fb ids layout_ marks height nodeX) :
    P.space dst.heap b'+before.size≤c.space before.heap m+dst.size+19+6*keyTime c epoch x := by
  obtain ⟨_,allocated⟩ := start_.enrolled
  obtain ⟨s,t,leaf,heap,after_⟩ := allocated.fresh
  have price := leaf.space
  change s.heap=mid.heap at heap
  change t.heap=afterW.heap at after_
  rw [heap,after_] at price
  have live : c.area m⊆before.heap.keys := old.index.joint.live.trans
    (Payload.kept (show Preserves own before.heap by rw [eq];exact First.retain _ _))
  have prior := same_reserve live (live.trans (Payload.kept start_.reached.before))
  have new_ : post.area b⊆afterW.heap.keys := by rw [←after_];exact leaf.archive.index.joint.live
  have active := same_reserve new_ done.staged.desk.valid.joint.live
  have more : mid.heap.keys⊆afterW.heap.keys := Payload.kept allocated.before
  have pass := Finset.card_le_card more
  have admitted := tail_space done.registry
  have size : (jobs epoch.tree.fresh hasRoot (logs c epoch x height nodeX)).length≤keyTime c epoch x+1 := by
    have short_ := short (x:=x) tree_
    rw [events_eq _ _ tree_.ready.root_] at short_
    cases hasRoot <;> simp [jobs,siblings] <;> omega
  change P.space dst.heap b'+before.heap.keys.card≤c.space before.heap m+dst.heap.keys.card+_+_
  omega

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
