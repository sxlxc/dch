module

public import DCH.Hull.ChartBucketRisePatchStockData
import Mathlib.Tactic

/-! In-place edits preserve each previously indexed descriptor. A later ancestor changes only rows reserved for that ancestor. -/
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

def LivePages (c : Config) := ∀i,c.active i → c.page i∈c.pages

theorem Backed.pointers
    (panel : Backed c m fb h x height parent a f_ pin_ A src_ changed_ remaining above barrier)
    (start_ : Forward c fb h c.page x first parent.1 height (Carry.child c x (height+1) parent) child_
      changed_ (remaining∪excluded c m barrier) trash (Carry.frame c x (height+1) parent::stack) u)
    (done : PublishedOne c c m fb u v trash stack c.page x height parent a f_ pin_ A
      (Carry.slot (region (clean u.heap trash) (remaining∪excluded c m barrier)))
      (region (clean u.heap trash) (remaining∪excluded c m barrier)) (key c c.page (height+1) child_))
    (live : LivePages c) :
    Pointers c (clean u.heap trash) (clean v.heap trash) := by
  intro j active d at_
  have current := panel.current
  by_cases eq : c.page j=f_.page
  · rw [eq] at at_ ⊢
    have old := descriptor current.reserved.physical
    obtain ⟨row,read,word⟩ := old
    have before_ : Held (Arena.project (clean u.heap trash)) f_.page 3 (.ptr a.descriptor) := by
      refine ⟨row,?_,word⟩
      rw [Arena.project_lookup,start_.effect.outside _ (current.protect _ (by simp [Layout.mask])),
        ←Arena.project_lookup]
      exact read
    rw [Carry.field_unique at_ before_]
    exact descriptor done.reserved.physical
  have away : c.page j∉A∪f_.mutable := by
    intro hit
    have mem := current.houses.sub hit
    simp only [Finset.mem_insert,List.mem_toFinset] at mem
    have off : c.page j≠a.header := by
      intro head
      have rep := done.reserved.physical.contents
      rw [head] at mem
      exact mem.elim rep.base.distinct.symm (fun h => h.elim rep.tip.external.1.symm rep.external.2.1)
    have cell : c.page j∈c.area m := Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨_,live j active,Finset.mem_insert_self ..⟩)
    apply done.reserved.private_ _ cell eq off
    simp [Layout.mask]
    tauto
  obtain ⟨row,read,word⟩ := at_
  refine ⟨row,?_,word⟩
  rw [Arena.project_lookup,done.effect.outside _ away,←Arena.project_lookup]
  exact read

theorem Backed.through
    (panel : Backed c m fb h x height parent a f_ pin_ A src_ changed_ remaining above barrier)
    (step : Mutation q q' (A∪f_.mutable))
    (later : Preserves (mask q' (above∪barrier)) k) :
    Preserves (mask q (remaining∪barrier)) k := by
  intro i v rd
  rw [mask_lookup] at rd
  split at rd
  · contradiction
  rename_i out_
  apply later
  rw [lookup_mask _ (fun bad => out_ (Finset.union_subset_union panel.prior (Finset.Subset.refl _) bad))]
  refine (step.outside i ?_).trans rd
  intro bad
  apply out_
  refine Finset.mem_union_left _ (panel.panel.room ?_)
  exact (Finset.mem_union.mp bad).elim (Finset.mem_union_right _)
    (fun hi => Finset.mem_union_left _ (Finset.mem_union_left _ hi))

theorem Pointers.finalize
    (after : Preserves (mask h barrier) k)
    (outside : ∀i,c.active i → c.page i∉barrier) :
    Pointers c h k := by
  intro i live d held
  obtain ⟨v,read,link⟩ := held
  refine ⟨v,NavigationSpliceRepack.projected after _ _ ?_,link⟩
  rw [mask_project,lookup_mask _ (outside i live)]
  exact read

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
