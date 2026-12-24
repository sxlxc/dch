module

public import DCH.Hull.ChartBucketRisePatchCascadePull
import Mathlib.Tactic

/-! Protect the search stack, untouched ancestors and secondary images while repairing a parent. -/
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


def protect (trash : List ℕ) (upper : Finset ℕ) := trash.toFinset∪upper

theorem masked_region
    (prev : (a.mask p).toFinset⊆remaining) (less : above⊆remaining) :
    Kept (region (clean h trash) remaining)
      (Arena.project (masked a p h (protect trash above))) := by
  rw [region,clean,mask_project,mask_union,masked,mask_project]
  intro i row rd
  rw [mask_lookup] at rd
  split at rd
  · contradiction
  rename_i absent
  have rest := (Finset.notMem_union.mp absent)
  have free : i∉a.mask p := fun hi => rest.2 (prev (List.mem_toFinset.mpr hi))
  have off : i∉protect trash above :=
    fun hi => (Finset.mem_union.mp hi).elim rest.1 (fun x => rest.2 (less x))
  rw [lookup_mask _ off,Arena.project_lookup,a.outside _ _ free,←Arena.project_lookup]
  exact rd

theorem separated
    (panel : Backed c m fb (clean h trash) x height parent a f_ pin_ A src_ changed_ remaining above barrier) :
    Disjoint (envelope a (c.page parent.1) f_.mark)
      (protect trash (above∪excluded c m barrier)) := by
  rw [←panel.current.page_]
  have live := envelope_live panel.current.reserved.physical panel.current.houses.mark
  rw [clean,mask_keys] at live
  exact Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_left.mpr fun _ hit => (Finset.mem_sdiff.mp (live hit)).2,panel.clear⟩

theorem live_mask
    (safe : Disjoint (envelope a p marker_) A)
    (alive : A⊆h.keys) :
    A⊆(a.kept p h).keys := by
  intro i hit
  have free : i∉a.mask p := fun hi =>
    Finset.disjoint_right.mp safe hit (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hi))
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (alive hit)
  exact Finmap.mem_of_lookup_eq_some ((a.outside p h free).trans rd)

def shieldWires (h : Rows 6) (fb : Row) (tag : Point→ℕ) (a : Layout) (p : ℕ) (A : Finset ℕ)
    (ds : List ℕ) (xs : List Element) :=
  List.Forall₂ (Tip fb tag (Arena.project (masked a p h A))) ds xs

theorem wire_parts {ds : List ℕ} {xs : List Element}
    (ready : shieldWires h fb c.tag a p A ds xs) :
    let base := NavigationPublishSplit.available (externalHeap h a.children) p a.descriptor a.header
      a.ordinary (More A a.history)
    List.Forall₂ (fun i z => Ref id base (.tip z) i) ds xs ∧
      ∀z∈xs,Bounds id (Carry.slot base) fb c.tag base z := by
  unfold shieldWires at ready
  rw [projected_mask] at ready
  refine ⟨ready.imp (fun _ _ t => t.1),?_⟩
  intro z hit
  obtain ⟨_,ok⟩ := Carry.tip_mem ready hit
  exact ok.2

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
