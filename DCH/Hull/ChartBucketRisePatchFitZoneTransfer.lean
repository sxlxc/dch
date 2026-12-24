module

public import DCH.Hull.ChartBucketRisePatchFitZoneUpdate
import Mathlib.Tactic

/-! Reattach every protected bottom page under the updated assignment of internal storage. -/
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

variable {r' : Splice} {B : Finset ℕ}

open Sentinels.Symbolic (nodes powers)
open SymbolicPath (Snapshot)
variable {tX : Tier n} {yT : Tier (height+1)}

variable {marks : ℕ→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store ℕ} {tag : Point→ℕ}
open NavigationSpliceRepack (hide)
open PageResidentMachine (item)

theorem Zoning.restrict
    (design : Zoning c m h source ids layout_ marks)
    (mem : i∈ids) (pages : c.page i∈c.pages)
    (old : Reserved c m h (c.page i) (layout_ i)) :
    Reserved c m (mask h (outsideZones c layout_ marks ids i)) (c.page i) (layout_ i) := by
  let E := outsideZones c layout_ marks ids i
  have dis := Finset.disjoint_left.mp (design.others mem)
  have area : ∀j∈(layout_ i).mask (c.page i),j∉E :=
    fun _ hi => dis (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hi))
  have sub : E⊆zoneSet c layout_ marks ids := zoneSet_mono (Finset.erase_subset ..)
  have image_ : ∀j∈(m (c.page i)).image.rows,j∉E := fun _ hi =>
    Finset.disjoint_right.mp (design.secondary.mono_left sub) (Finset.mem_biUnion.mpr ⟨_,pages,hi⟩)
  have tip : ∀j,marker h (layout_ i).descriptor=some (.ptr j) → j∉E := by
    intro j hi
    obtain rfl := Word.ptr.inj (Option.some.inj (hi.symm.trans (design.mark _ mem)))
    exact dis (Finset.mem_insert_self ..)
  refine ⟨old.physical.restrict area image_ tip,old.private_,?_⟩
  intro j hi
  rw [Shield.marker,lookup_mask _ (area _ (by simp [Layout.mask]))] at hi
  exact old.tip _ hi

theorem MovedZones.bottom
    (mv : MovedZones c post m own source ids layout_ marks j a)
    (ext : Expanded c post m b own k epoch.tree.fresh epoch.db)
    (joint : Joint c.registry c.extra c.pages c.page c.point own epoch.db.links m)
    (design : Zoning post b k source ids (Function.update layout_ j a) marks)
    (mem : z.1∈ids)
    (ne : z.1≠j)
    (keep : Preserves (mask own (outsideZones c layout_ marks ids z.1)) k)
    (old : LocalBottom c m (mask own (outsideZones c layout_ marks ids z.1)) source fb z (layout_ z.1)) :
    let layout' := Function.update layout_ j a
    LocalBottom post b (mask k (outsideZones post layout' marks ids z.1)) source fb z (layout' z.1) := by
  let E := outsideZones c layout_ marks ids z.1
  let E' := outsideZones post (Function.update layout_ j a) marks ids z.1
  have saved : Preserves (mask own E) (mask k E') := by
    intro i row rd
    have in_ : i∈(mask own E).keys := Finmap.mem_of_lookup_eq_some rd
    rw [mask_keys] at in_
    obtain ⟨live,off_⟩ := Finset.mem_sdiff.mp in_
    exact (lookup_mask _ (fun hit => off_ (mv.exterior hit live))).trans (keep _ _ rd)
  have pass : Preserves (mask (mask own E) (images c m)) (mask (mask k E') (images post b)) := by
    have sub : Preserves (mask (mask own E) (images c m)) (mask (mask k E') (images c m)) := hide saved _
    exact fun _ _ rd => mask_subset ext.image _ _ _ (sub _ _ rd)
  obtain ⟨tab,⟨w,shown⟩,bound⟩ := old
  have same := ext.growth_.address _ tab.active
  have view_ := ext.writable tab (mask_keep _ _) keep
  have full : Reserved post b k (post.page z.1) (Function.update layout_ j a z.1) := by
    rw [Function.update_of_ne ne];exact view_.reserved
  have stored := design.restrict mem (ext.joint.allocated _ view_.active) full
  rw [Function.update_of_ne ne] at stored
  have headers₀ := fleet_headers (c:=c) joint (pane_kept c m own E)
  have headers₁ := fleet_headers (c:=post) ext.joint (pane_kept post b k E')
  show LocalBottom post b (mask k E') source fb z (Function.update layout_ j a z.1)
  rw [Function.update_of_ne ne]
  refine ⟨writable_under view_ stored ?_ ?_,⟨w,shown.move headers₀ headers₁ ext.growth_ pass⟩,?_⟩
  · have eq : store post z=store c z := by simp only [store,tree,ext.growth_.tag]
    rw [Aligned,eq,same]
    have mixed : Preserves (masked (layout_ z.1) (c.page z.1) (mask own E) (images c m))
        (masked (layout_ z.1) (c.page z.1) (mask k E') (images post b)) := by
      rw [←kept_mask,←kept_mask]
      exact (layout_ z.1).mono _ pass
    exact relabel_rows ext.growth_ tab.align mixed
  · exact fun _ _ rd => saved _ _ ((layout_ z.1).subset _ _ _ _ (tab.table.keys _ _ rd))
  · have key_ : key post post.page 1 z=key c c.page 1 z := by
      obtain ⟨i,st⟩ := z
      rw [Carry.key_node,Carry.key_node,Carry.datum,Carry.datum,ext.growth_.tag]
      change post.page i=c.page i at same
      rw [same]
    unfold ReadyRoot
    rw [key_,ext.growth_.tag]
    exact bound.more pass

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
