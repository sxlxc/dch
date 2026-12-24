module

public import DCH.Hull.ChartBucketRisePatchCascadePublishAdvance
import Mathlib.Tactic

/-! Read the symbolic repair at the addresses that will be published. -/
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

variable {labels : Finset ℕ} {layout' : ℕ→Layout} {marks' : ℕ→ℕ}

variable {labels' : Finset ℕ} {layouts : ℕ→Layout} {numbers : ℕ→ℕ}
    {E F B : Finset ℕ} {gr' : Carry.Results (height+1)}

variable {pg : ℕ→ℕ} {ev : Sentinels.Symbolic.Event} {events : List Sentinels.Symbolic.Event}
open Split.Log (Raw Region)

theorem repaired_names
    (data : Data c m h source fb first height parent a)
    (older : ∀i,c.active i → P.page i=c.page i)
    (pair : (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)).result=.two lhs rhs)
    (pieces : Shapes post P b' k fb labels layout' marks' height
      (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent)))
    (map_ : ∀i∈labels,P.page i=pg i) :
    ((namedStore c c.page (height+1) parent).repair (degree c.exponent) (namedFocus c c.page x (height+1) parent)
      (.two (key c pg (height+1) lhs) (key c pg (height+1) rhs))).ret=
    (fixPage c x (height+1) parent (growth c x first parent.1 (height+1) (Carry.child c x (height+1) parent))).ret.map
      (Sentinels.Symbolic.RecordKeys.Store.named c.tag (location P.page (height+1))) := by
  have line := names_active data.young (page:=P.page) (fun i _ => older i)
  have same : namedStore c P.page (height+1) parent=namedStore c c.page (height+1) parent := by
    simp only [namedStore,Sentinels.Symbolic.RecordKeys.Store.named,line]
  have focus_ : namedFocus c P.page x (height+1) parent=namedFocus c c.page x (height+1) parent := by
    rw [←searched,←searched,same]
  have named := Carry.page_named pair c x parent P.page
  rw [same,focus_] at named
  have ready := congrArg (fun z => z.ret) named
  unfold Shapes at pieces
  rw [pair] at pieces
  have left := map_ lhs.1 (pieces _ List.mem_cons_self).mem.top
  have right := map_ rhs.1 (pieces _ (List.mem_cons_of_mem _ List.mem_cons_self)).mem.top
  obtain ⟨l,t⟩ := lhs
  obtain ⟨r,s⟩ := rhs
  change P.page l=pg l at left
  change P.page r=pg r at right
  simp only [Carry.key_node,left,right] at ready ⊢
  exact ready

theorem sibling_below (fresh_ : Carry.Fresh first (height+1) gr') :
    gr'.fresh∉siblings gr'.events := by
  intro hit
  obtain ⟨ev,he,eq⟩ := List.mem_map.mp hit
  exact (fresh_.below ev he ev.sibling (by simp)).ne eq

theorem Shape.both
    (pair : gr'.result=.two lhs rhs)
    (left : Shape post P b' k fb labels layout' marks' height lhs)
    (right : Shape post P b' k fb labels layout' marks' height rhs) :
    Shapes post P b' k fb labels layout' marks' height gr' := by
  intro t hit
  rw [pair] at hit
  rcases List.mem_cons.mp hit with rfl|hit
  · exact left
  obtain rfl := List.mem_singleton.mp hit
  exact right

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
