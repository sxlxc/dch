module

public import DCH.Hull.ChartBucketRisePatchCascadePublishOriginal
import Mathlib.Tactic

/-! All internal pages of a sibling branch still have their original layouts. -/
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

variable (joint : Joint c.registry c.extra c.pages c.page c.point own epoch.db.links m)
    (design : Zoning c m own source ids layout_ marks)
    (current : FleetHeaders post b (mask k (images P b')))
    (grow_ : Growth c post i)
    (incl : Inclusion post P)
    (save : Preserves (mask (mask own A) (images c m)) (mask k (images P b')))

include joint design current grow_ incl save in
theorem unchanged
    (old : OwnedTree c m own source epoch fb ids layout_ marks height nodeX)
    (built : BuiltIn c m own source fb ids layout_ marks height nodeX)
    (apart : OffBranch c ids layout_ marks A height nodeX) :
    Member ids height nodeX ∧
      Scaffold post P b' k fb ids layout_ marks false height nodeX := by
  induction height with
  | zero =>
    have layer := old.layout
    rw [Layer] at layer
    refine ⟨layer.1,?_⟩
    rw [BuiltIn] at built
    rw [Scaffold]
    refine old_bottom built (fleet_headers (c:=c) joint (pane_kept _ _ _ _)) (b:=b) ?_ grow_ incl ?_
    · intro j active r read
      exact current j active r (hide (mask_keep _ _) _ _ _ read)
    · let E := outsideZones c layout_ marks ids nodeX.1
      have same : outsideZones P layout_ marks ids nodeX.1=E := by
        unfold E outsideZones zoneSet
        refine Finset.biUnion_congr rfl ?_
        intro i hit
        have live := design.active _ (Finset.mem_erase.mp hit).2
        rw [zone,zone,(incl.prior _ ((grow_.active _).mpr (Or.inr live))).2,grow_.address _ live]
      have point : Preserves (mask (mask own A) (images c m)) (mask k (images P b')) := save
      have old_ := apart.sub layer.1
      change A⊆E at old_
      rw [same,mask_union,mask_union,Finset.union_comm E,Finset.union_comm E]
      rw [mask_union,Finset.union_comm,←mask_union] at point
      rw [←mask_union,←mask_union]
      intro i r read
      rw [mask_lookup] at read ⊢
      split at read
      · contradiction
      · rename_i off
        rw [ite_eq_right off]
        exact point _ _ ((lookup_mask _ (fun hit => off (old_ hit))).trans read)
  | succ n ih =>
    have layer := old.layout
    rw [Layer] at layer
    have root_ := original_parent joint design grow_ incl save old built apart
    have lower (e) he := ih (old.child (e:=e) he) (old.stored_child he) (apart.below (nodes_below he))
    exact ⟨⟨layer.1,fun _ he => (lower _ he).1⟩,root_.1,.inl root_.2,fun _ he => (lower _ he).2⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
