module

public import DCH.Hull.ChartBucketRisePatchCascadePublishBottomPortal
import Mathlib.Tactic

/-! The pre-admission page data for the actual replacement, with the root and all siblings distinguished. -/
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

def Station (P : Config) (h : Rows 6) (fb : Row) (top : Bool) (n : ℕ) (t : Tier (n+1))
    (a : Layout) : Prop :=
  PageView h fb P.tag (P.page t.1) a (namedStore P P.page n t) ∨
    (top=true ∧ Room h fb P.tag (P.page t.1) a (namedStore P P.page n t) ∧ Portal P h fb n t a.header)

def Scaffold (post P : Config) (b' : Fleet) (heap : Rows 6) (fb : Row) (ids : Finset ℕ)
    (layout_ : ℕ→Layout) (marks : ℕ→ℕ) : Bool → (n : ℕ) → Tier (n+1) → Prop
  | _,0,z => Bottom post P (mask heap (outsideZones P layout_ marks ids z.1)) (images P b')
      fb z (layout_ z.1)
  | top,n+1,t => Metadata heap P.page P.tag n t (layout_ t.1) ∧
    Station P (mask heap (images P b')) fb top (n+1) t (layout_ t.1) ∧
    ∀e∈t.2.dir.items,Scaffold post P b' heap fb ids layout_ marks false n e.data

variable {top : Bool}

theorem Scaffold.ready
    (sc : Scaffold post P b' h fb ids layout_ marks top height nodeX)
    (mem : Member ids height nodeX)
    (cache : Cached g₀ (height+1) nodeX)
    (rel : Transfer post P h k)
    (joint : Joint P.registry P.extra P.pages P.page P.point k db.links b')
    (link : ∀i,P.active i → LinkedHead P k i)
    (payload : Preserves source k)
    (design : Zoning P b' k source ids layout_ marks)
    (reserved : ∀i∈ids,Reserved P b' k (P.page i) (layout_ i)) :
    Interior P b' k layout_ height nodeX ∧
      Standing P b' k source fb ids layout_ marks height nodeX ∧
      (top=false → BuiltIn P b' k source fb ids layout_ marks height nodeX) := by
  induction height generalizing top with
  | zero =>
    rw [Scaffold] at sc
    have bottom := sc.local_ mem.top cache rel joint (link _ (design.active _ mem.top))
      payload design (reserved _ mem.top)
    exact ⟨trivial,bottom.1,fun _ => bottom⟩
  | succ n ih =>
    rw [Scaffold] at sc
    rw [Member] at mem
    rw [Cached] at cache
    have rest (e) (he : e∈nodeX.2.dir.items) :=
      ih (sc.2.2 e he) (mem.2 e he) (well_item cache.2 he)
    have under := (rel.hide (images P b')).kept
    have counts_ := sc.1
    rw [Interior,Standing,BuiltIn]
    refine ⟨⟨reserved _ mem.1,⟨counts_.ordinary,counts_.history,counts_.length,counts_.distinct,
      counts_.pointers.imp (fun _ _ read => read.mono rel.kept)⟩,fun e he => (rest e he).1⟩,
      ⟨?_,fun e he => (rest e he).2.2 rfl⟩,fun eq => ⟨?_,fun e he => (rest e he).2.2 rfl⟩⟩
    · rcases sc.2.1 with view_|⟨_,room,_⟩
      · exact view_.room.mono under
      · exact room.mono under
    · rcases sc.2.1 with view_|⟨same,_⟩
      · exact view_more view_ under
      · simp [eq] at same

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
