module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericStorage
import Mathlib.Tactic

/-! A fresh split page keeps its two directories and child spine when the registry back-pointer is installed. -/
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


theorem cells_outside (phys : Storage h p slot a) (hit : i∈cells a.children) :
    i∉pages a p := by
  intro page_
  have inside := live phys.contents _ page_
  rw [externalHeap,NavigationProtectedRefresh.cleared_keys] at inside
  exact (Finset.mem_sdiff.mp inside).2 (List.mem_toFinset.mpr hit)

theorem storage_enrol
    (phys : Storage h p (Enrol.start hd) a)
    (step : NewPage c P m b h k epoch i p hd') :
    Storage k p (Enrol.start hd) a := by
  have away (i) (hi : i∈cells a.children) : i≠p :=
    fun eq => cells_outside phys hi (by simp [pages,eq])
  have spine : Spine k a.children := by
    refine ⟨phys.spine.unique,phys.spine.chain.move ?_⟩
    intro e he
    exact step.same _ (phys.spine.chain.live he) (away _ (List.mem_map_of_mem he))
  obtain ⟨row,read,ptr⟩ := phys.head
  have same := step.same _ (Finmap.mem_of_lookup_eq_some read) phys.contents.tip.distinct
  obtain ⟨_,rd,add⟩ := step.added
  have prior_ := NavigationSpliceRepack.lift phys.contents (localKept _ _)
  refine ⟨addresses (enrolled prior_ rd add) spine ?_ (fun _ _ => Finset.notMem_empty _),
    spine,⟨row,same.trans read,ptr⟩,phys.header⟩
  intro i hi
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hi
  rw [spare_keys]
  exact Finset.mem_sdiff.mpr ⟨spine.chain.live mem,
    fun he => cells_outside phys hi (List.mem_toFinset.mp he)⟩

theorem storage_other
    (phys : Storage h p slot a)
    (step : NewPage c P m b h k epoch i j hd)
    (off : j∉a.mask p) (ext : j∉slot.image.rows) : Storage k p slot a := by
  apply phys.transport
  · intro i hit
    exact step.same _ (phys.live i hit) (fun eq => off (eq ▸ hit))
  · intro i hit
    exact step.same _ (Payload.kept (a.subset _ _) (image_kept phys.contents hit))
      (fun eq => ext (eq ▸ hit))
  · exact fun _ _ => step.project _

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
