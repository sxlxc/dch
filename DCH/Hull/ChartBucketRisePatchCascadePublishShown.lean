module

public import DCH.Hull.ChartBucketRisePatchCascadePublishLit
import Mathlib.Tactic

/-! One induction recovers the ordinary search tree, its historical companion, and every stored pair of endpoints. -/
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
structure Shown (P : Config) (m : Fleet) (h : Rows 6) (fb : Row)
    (g : ℕ→Sentinels.Symbolic.Site) (n : ℕ) (t : Tier n) : Prop where
  display : ∃w,Display P m (mask h (images P m)) fb n t w
  limits : ∀j∈nodes n t,Enrol.Extent P.tag h (frozen P m h) fb (m (P.page j)).header (g j)

theorem Lit.show_tree
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (done : Filed c post P m b b' epoch fb x height nodeX v dst frame source u.heap page hasRoot)
    (tree_ : StoredTree c m own source epoch fb ids layout_ marks height nodeX)
    (ok : Lit post P (mask (mask v.heap frame.keys) (images post b)) fb n t)
    (cached : Cached g₀ n t) : Shown P b' (mask dst.heap frame.keys) fb g₀ n t := by
  induction n with
  | zero =>
    obtain ⟨j,seat⟩ := ok
    refine ⟨⟨.nil,terminal start_ done tree_ seat⟩,?_⟩
    intro j hit
    obtain rfl := List.mem_singleton.mp hit
    have eq : g₀ t.1=Sentinels.Symbolic.self 0 t := cached
    rw [eq]
    exact leaf_extent start_ done seat
  | succ n ih =>
    rw [Lit] at ok
    rw [Cached] at cached
    obtain ⟨head,s,page_⟩ := ok.1.publish start_ done tree_ cached.2
    let heap := mask dst.heap frame.keys
    have children : ∀e∈t.2.dir.items,Shown P b' heap fb g₀ n e.data :=
      fun _ he => ih (ok.2 _ he) (well_item cached.2 he)
    refine ⟨⟨.ptr s,?_⟩,?_⟩
    · rw [Display]
      exact ⟨head,⟨s,rfl,page_⟩,fun _ mem => (children _ mem).display⟩
    · intro j hit
      rcases List.mem_cons.mp hit with rfl|mem
      · have eq : g₀ t.1=Sentinels.Symbolic.self (n+1) t := cached.1
        rw [eq]
        exact restore_extent (c:=P) (m:=b') (page_.site (Flat.closed done.stored.joint done.public_))
      · obtain ⟨e,hit,sub⟩ := List.mem_flatMap.mp mem
        exact (children _ hit).limits _ sub

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
