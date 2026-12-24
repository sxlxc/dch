module

public import DCH.Hull.ChartBucketRisePatchStockFinish
import Mathlib.Tactic

/-! Produce the masked first operand directly from the old archive and the actual bottom-page write. -/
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

theorem Separate.protected
    (old : Separate c h source fb z a remaining)
    (writable : Writable c m h source fb z a)
    (archive : Archive c h m epoch (frozen c m h) fb)
    (payload : Preserves source (frozen c m h)) :
    Separate c h source fb z a (remaining∪images c m) := by
  have joint := archive.index.joint
  have member := joint.allocated _ writable.active
  have stored := writable.reserved
  have images_ := images_kept joint member stored.physical.header stored.private_
  refine ⟨Finset.union_subset old.live images_,?_,?_,?_⟩
  · rw [Aligned,masked,←mask_union]
    exact align_meet old.aligned writable.align
  · intro i row rd
    have mem : i∈(frozen c m h).keys := Finmap.mem_of_lookup_eq_some (payload i row rd)
    rw [frozen,mask_keys] at mem
    have out_ : i∉images c m := fun hit => (Finset.mem_sdiff.mp mem).2 (images_inside _ _ hit)
    rw [masked,←mask_union,lookup_mask _ out_]
    exact old.source_ _ _ rd
  · intro i hit bad
    exact (Finset.mem_union.mp bad).elim (old.tip _ hit) (stored.tip _ hit)

theorem BottomEdit.restrict {B : Finset ℕ}
    (made : BottomEdit c post b own epoch fb height nodeX layout_ x mid r u v remaining l)
    (sub : B⊆remaining) :
    BottomEdit c post b own epoch fb height nodeX layout_ x mid r u v B l :=
  ⟨made.room,made.saved,made.made,Carry.to_slot (made.bound.mono
    (Patch.loosen _ (Finset.union_subset_union (Finset.Subset.refl _) sub)))⟩

theorem Begun.barriers
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (made : BottomEdit c post b own epoch fb height nodeX layout_ x mid r u v remaining l)
    (susp : Suspended c v trash stack) :
    trash.toFinset∪surround before frame ⊆ (mask mid.heap own.keys).keys := by
  obtain ⟨_,same,_⟩ := Fixed.anchor start_ state eq degree_ made.fixed susp
  obtain ⟨_,_,_,_,_,_,_,live⟩ := start_.reached.trash
  have sub : own.keys⊆before.heap.keys := Payload.kept (by rw [eq];exact First.retain _ _)
  refine Finset.union_subset ?_ (Finset.insert_subset_iff.mpr ⟨?_,Payload.kept start_.external⟩)
  · rw [same,mask_keys]
    intro i hi
    obtain ⟨hit,off⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨hit,fun bad => off (Finset.mem_insert_of_mem (sub bad))⟩
  · rw [mask_keys]
    exact Finset.mem_sdiff.mpr ⟨live,fun bad => fresh_free _ (sub bad)⟩

theorem Begun.protected_forward
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (made : BottomEdit c post b own epoch fb height nodeX layout_ x mid r u v (remaining∪images c m) l) :
    let z := bottom c x height nodeX
    let cut := bottomRange c layout_ z
    ∃next rest trash,Path c m own source epoch fb ids layout_ x 0 z next rest height nodeX ∧
      AnchorLive v trash (fresh before.heap) ∧
      trash.length=Seek.count c x (height+1) nodeX ∧
      Preserves (mask own cut) (clean v.heap trash) ∧
      Forward c fb (clean v.heap trash) c.page x epoch.tree.fresh next 0 z (z.1,l)
        cut (remaining∪excluded c m (surround before frame)) trash rest v := by
  obtain ⟨j,fs,trash,path,anchor,count,keep,start⟩ := start_.forward state eq degree_ made
  have sub := start_.barriers state eq degree_ made start.pending
  refine ⟨j,fs,trash,path,anchor,count,keep,start.growth_,start.same,start.page_,start.effect,start.pending,?_⟩
  apply Carry.to_slot
  apply made.bound.mono
  rw [region,region,clean,mask_project,mask_union,excluded,←Finset.union_assoc remaining,
    Finset.union_comm _ (surround _ _),←Finset.union_assoc trash.toFinset]
  exact Patch.loosen _ (Finset.union_subset_union sub (Finset.Subset.refl _))

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
