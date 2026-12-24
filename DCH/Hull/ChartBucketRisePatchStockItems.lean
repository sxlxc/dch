module

public import DCH.Hull.ChartBucketRisePatchPlanStock
import Mathlib.Tactic

/-! The actual post-edit directory has the focused child in place, with fresh references outside the parent. -/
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


theorem updated_named (c : Config) (page : ℕ→ℕ) (x : Leaf) (height : ℕ)
    (parent : Tier (height+2)) (t : Tier (height+1)) :
    (namedStore c page (height+1) (updatedParent c x height parent t)).dir=
      (Page.close (namedFocus c page x (height+1) parent).path (.tip (key c page (height+1) t))).ret :=
  congrArg (fun a => a.ret)
    (Page.close_named c.tag (location page (height+1)) (Up.focus c x (height+1) parent).path
      (.tip (Sentinels.Symbolic.entry (height+1) t))).symm

theorem updated_items (c : Config) (page : ℕ→ℕ) (x : Leaf) (height : ℕ)
    (parent : Tier (height+2)) (t : Tier (height+1)) :
    let f := namedFocus c page x (height+1) parent
    PageCollectMachine.items (namedStore c page (height+1) (updatedParent c x height parent t)).dir=
      prior f.path++key c page (height+1) t::following f.path := by
  simp [updated_named,NavigationRepairFocus.close_items,PageCollectMachine.items]

theorem updated_canonical
    (canonical : NavigationTraversal.Canonical (namedStore c page (height+1) parent).dir)
    (x : Leaf) (t : Tier (height+1)) :
    NavigationTraversal.Canonical (namedStore c page (height+1) (updatedParent c x height parent t)).dir := by
  have named := Page.seek_named c.tag (location page (height+1)) x parent.2.dir []
  simp only [List.map_nil] at named
  have same : ((namedStore c page (height+1) parent).dir.seek (Key.named c.tag x) []).ret.1=
      namedFocus c page x (height+1) parent := congrArg (fun u => u.ret.1) named
  rw [updated_named,←same]
  exact NavigationCanonical.close _ (NavigationCanonical.seek _ canonical [] (by simp [NavigationCanonical.Path]))
    _ (.tip _)

def outsideRows (c : Config) (m : Fleet) (fb : Row) (h : Rows 6) (a : Layout) (p : ℕ)
    (st : Sentinels.Symbolic.RecordKeys.Store ℕ) :=
  let base := Arena.project (F:=4) (masked a p h (images c m))
  ∀e∈PageCollectMachine.items st.dir,Bounds id (Carry.slot base) fb c.tag base e

theorem Backed.rows
    (panel : Backed c m fb h x height parent a f_ pin_ A src_ changed_ remaining above barrier)
    (start_ : Forward c fb h c.page x first parent.1 height (Carry.child c x (height+1) parent) child_
      changed_ (remaining∪excluded c m barrier) trash (Carry.frame c x (height+1) parent::stack) u)
    (keep : Kept (region (clean u.heap trash) (remaining∪excluded c m barrier))
      (Arena.project (masked a f_.page k (images c m)))) :
    outsideRows c m fb k a f_.page (namedStore c c.page (height+1)
      (updatedParent c x height parent child_)) := by
  intro e mem
  rw [updated_items] at mem
  rcases List.mem_append.mp mem with prior_|next_
  · have seen := panel.references e (List.mem_append_left _ prior_)
    exact Carry.to_slot ((seen.mono (sheltered_pass start_.effect _)).mono keep)
  rcases List.mem_cons.mp next_ with rfl|rest
  · exact Carry.to_slot (start_.ready.mono keep)
  have seen := panel.references e (List.mem_append_right _ rest)
  exact Carry.to_slot ((seen.mono (sheltered_pass start_.effect _)).mono keep)

theorem Backed.kept
    (panel : Backed c m fb h x height parent a f_ pin_ A src_ changed_ remaining above barrier)
    (step : Mutation q q' (A∪f_.mutable))
    (after : Preserves (mask q' (above∪barrier)) k) :
    Kept (region q (remaining∪excluded c m barrier)) (Arena.project (masked a f_.page k (images c m))) := by
  rw [region,←mask_project]
  apply NavigationSpliceRepack.projected
  intro i v rd
  rw [mask_lookup] at rd
  split at rd
  · contradiction
  rename_i off
  simp only [excluded,Finset.mem_union,not_or] at off
  have away : i∉a.mask f_.page := fun hit => off.1 (panel.covers
    (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hit)))
  have unchanged : i∉A∪f_.mutable := by
    intro hit
    have inside := panel.current.houses.sub hit
    simp only [Finset.mem_insert,List.mem_toFinset] at inside
    apply away
    simp [Layout.mask]
    tauto
  rw [masked,lookup_mask _ off.2.1,a.outside _ _ away]
  apply after
  rw [lookup_mask _ (by simp [off.2.2,show i∉above from fun bad => off.1 (panel.prior bad)])]
  exact (step.outside _ unchanged).trans rd

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
