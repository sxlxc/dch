module

public import DCH.Hull.ChartBucketRisePatchCascadePublishOldBottom
import Mathlib.Tactic

/-! Replay the directories in an unchanged branch on the pre-admission heap. -/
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

include joint design grow_ incl save in
theorem original_parent
    (old : OwnedTree c m own source epoch fb ids layout_ marks (height+1) parent)
    (built : BuiltIn c m own source fb ids layout_ marks (height+1) parent)
    (apart : OffBranch c ids layout_ marks A (height+1) parent) :
    Metadata k P.page P.tag height parent (layout_ parent.1) ∧
    PageView (mask k (images P b')) fb P.tag (P.page parent.1) (layout_ parent.1)
      (namedStore P P.page (height+1) parent) := by
  have layer := (old.isolate built design joint apart).layer
  rw [Layer] at layer
  have data := layer.2.2.1
  have same (j) (live : c.active j) : P.page j=c.page j :=
    (incl.prior _ ((grow_.active j).mpr (Or.inr live))).2.trans (grow_.address _ live)
  have named := names_active data.young (page:=P.page) (fun j _ => same j)
  have eq : namedStore P P.page (height+1) parent=namedStore c c.page (height+1) parent := by
    simp only [namedStore,Sentinels.Symbolic.RecordKeys.Store.named,incl.tag,grow_.tag,named]
  refine ⟨⟨data.ordinary,data.history,data.length,data.distinct,?_⟩,?_⟩
  · rw [incl.tag,grow_.tag,named]
    have links := restrict_links (c:=c) (A:=images c m) (fb:=fb)
      (slots:=Carry.slot (Arena.project (mask (mask own A) (images c m))))
      ((data.children c.page (fun _ _ => rfl)).imp (fun _ _ x => x.1)) (by
        intro elem hit
        obtain ⟨e,he,rfl⟩ := identify_child (c:=c) layer.2.2.2 hit
        exact ((old.child he).isolate (old.stored_child he) design joint (apart.below (nodes_below he))).bound)
    exact links.imp (fun _ _ ptr => (ptr.mono (NavigationSpliceRepack.projected save)).mono
      (NavigationSpliceRepack.projected (mask_keep _ _)))
  · rw [incl.tag,grow_.tag,same _ data.active,eq]
    exact (old.view_under built design joint apart).more save

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
