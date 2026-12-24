module

public import DCH.Hull.ChartBucketRisePatchPanelRoom
import Mathlib.Tactic

/-! An input-only representation condition for arbitrary height. Each subtree has a finite write region, sibling tips survive edits in that region, and the next lower level excludes the ancestor pages. -/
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

open Patch (Plate sideArea Encased Face)
open NavigationRetirement (Owned)
open NavigationSpliceRepack (projected)
variable {α : Type} {addr flags_ : α→ℕ} {tag : Point→ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α}
    {image : Incremental.ResidentBase.Image} {reg : ℕ}

variable {s₀ : Sentinels.Symbolic.RecordKeys.Store ℕ} {node₁ node₂ : Item α}

variable {slice : Finset ℕ}

def Usable (c : Config) (m : Fleet) (h source : Rows 6) (fb : Row) (layout_ : ℕ→Layout) :
    (height : ℕ) → Tier (height+1) → Finset ℕ → Finset ℕ → Prop
  | 0,z,allowed,above => Separate c h source fb z (layout_ z.1) above ∧ bottomRange c layout_ z⊆allowed
  | n+1,t,allowed,above =>
    let a := layout_ t.1
    let p := c.page t.1
    Room h fb c.tag p a (namedStore c c.page (n+1) t) ∧
    ∃mk,marker h a.descriptor=some (.ptr mk) ∧
      Disjoint (envelope a p mk) above ∧
      ∀x,∃slice, Disjoint (envelope a p mk) slice ∧
        (∀i∈(m p).image.rows,i∉slice) ∧ slice∪(a.mask p).toFinset ⊆ allowed ∧
        lowerSafe c fb h x n t (envelope a p mk∪above∪slice) ∧
        Usable c m h source fb layout_ n (Carry.child c x (n+1) t) slice (envelope a p mk∪above)

theorem Usable.plan {allowed : Finset ℕ}
    (old : Usable c m own source fb layout_ n₀ origin allowed above)
    (layer : Layer c m own source epoch fb ids layout_ n₀ origin)
    (path : ∀W⊆allowed,∃final_,Levels c c m fb own c.page x epoch.tree.fresh n₀ origin j
      W above stack height nodeX final_) :
    let z := bottom c x n₀ origin
    ∃remaining,Separate c own source fb z (layout_ z.1) remaining ∧
      ∃j stack final_,Levels c c m fb own c.page x epoch.tree.fresh 0 z j (bottomRange c layout_ z)
        remaining stack height nodeX final_ := by
  induction n₀ generalizing j stack allowed above with
  | zero =>
    rw [Usable] at old
    exact ⟨above,old.1,j,stack,path _ old.2⟩
  | succ n ih =>
    rw [Usable] at old
    rw [Layer] at layer
    obtain ⟨room,mk,ptr,away,access⟩ := old
    obtain ⟨slice,clear,secondary,cap,other,next⟩ := access x
    have child : Layer c m own source epoch fb ids layout_ n (Carry.child c x (n+1) origin) :=
      (retrace (Sentinels.Symbolic.powers c.tag) x layer.2.2.2 []).1
    rw [bottom]
    apply ih (j:=origin.1) (stack:=Carry.frame c x (n+1) origin::stack) next child
    intro W lower
    obtain ⟨_,_,_,_,panel,fit_⟩ := room.panel layer.2.2.1 ptr clear away secondary lower other
    obtain ⟨final_,rest⟩ := path _ (fit_.trans cap)
    exact ⟨final_,.up panel rest⟩

theorem Usable.agenda {allowed : Finset ℕ}
    (old : Usable c m own source fb layout_ height nodeX allowed ∅)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_) (x : Leaf) :
    ∃remaining,Agenda c m own source epoch fb height nodeX ids layout_ x remaining := by
  obtain ⟨remaining,apart,_,_,_,levels⟩ := old.plan (x:=x) (j:=epoch.tree.fresh) (stack:=[]) state.layers
    (fun W _ => ⟨W,.root⟩)
  exact ⟨remaining,agenda_of_levels apart levels⟩

structure Accessible (c : Config) (m : Fleet) (own source : Rows 6) (epoch : Epoch) (fb : Row)
    (height : ℕ) (nodeX : Tier (height+1)) (ids : Finset ℕ) (layout_ : ℕ→Layout) : Prop where
  ready : Hierarchy c m own source epoch fb height nodeX ids layout_
  passive : ∃allowed,Usable c m own source fb layout_ height nodeX allowed ∅

theorem accessible_root (state : Hierarchy c m own source epoch fb 0 z ids layout_) :
    Accessible c m own source epoch fb 0 z ids layout_ := by
  have layer := state.layers
  rw [Layer] at layer
  have tab := layer.2.2.table
  refine ⟨state,bottomRange c layout_ z,?_⟩
  rw [Usable]
  refine ⟨⟨Finset.empty_subset _,?_,?_,fun _ _ => Finset.notMem_empty _⟩,Finset.Subset.refl _⟩
  · rw [masked,mask_empty];exact tab.alignment
  · rw [masked,mask_empty];exact tab.keys

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
