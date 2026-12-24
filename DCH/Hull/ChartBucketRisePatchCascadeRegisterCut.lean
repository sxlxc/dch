module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterPath
public import DCH.Hull.ChartBucketRisePatchCascadeStart
import Mathlib.Tactic

/-! The first split creates a fresh secondary header while preserving existing headers. -/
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


variable {st : Entries} {site_ : Carry.Focus} {low high : Element} {ls rs : List Cell}
  {cell : Cell} {depth : ℕ}
variable {lo hi : ℕ} {sl sr : Entries} {other desc hdr : ℕ}

open Split.Log (Raw Region)
variable {ev : Sentinels.Symbolic.Event} {events : List Sentinels.Symbolic.Event}
    {tag : Point→ℕ}

variable {requested : List ℕ} {new_ : ℕ→ℕ} {hd₂ : ℕ}
theorem cut_desk
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (made : BottomCut c post b own epoch fb height nodeX layout_ x mid r u v (remaining∪images c m) l k' p d)
    (clear : let z := bottom c x height nodeX
      Separate c own source fb z (layout_ z.1) (remaining∪images c m))
    (safe : let z := bottom c x height nodeX
      (mask mid.heap own.keys).keys∪(remaining∪images c m)⊆
        ((layout_ z.1).kept (c.page z.1) u.heap).keys)
    (old : Archive c own m epoch (frozen c m own) fb)
    (stable : Stream.Stable c own m epoch fb w)
    (same : trash.toFinset=mid.heap.keys\(Insert.insert (fresh before.heap) before.heap.keys)) :
    Origin c post m b own epoch ∧ Desk post b epoch u.heap v.heap ∧
      Disjoint (trash.toFinset∪surround before frame) (post.area b) ∧
      Preserves source (visible v.heap trash (remaining∪excluded c m (surround before frame))) ∧
      ∃hd,Blank post b (mask (visible v.heap trash (remaining∪excluded c m (surround before frame))) source.keys) p hd := by
  have sub : trash.toFinset∪surround before frame ⊆ (mask mid.heap own.keys).keys := by
    obtain ⟨_,_,_,_,_,_,_,here⟩ := start_.reached.trash
    have part : own.keys⊆before.heap.keys := Payload.kept (by rw [eq];exact First.retain _ _)
    refine Finset.union_subset ?_ (Finset.insert_subset_iff.mpr ⟨?_,Payload.kept start_.external⟩)
    · rw [same,mask_keys]
      intro i hi
      obtain ⟨hit,off⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr ⟨hit,fun bad => off (Finset.mem_insert_of_mem (part bad))⟩
    · rw [mask_keys]
      exact Finset.mem_sdiff.mpr ⟨here,fun bad => fresh_free _ (part bad)⟩
  let upper := remaining∪excluded c m (surround before frame)
  let union_ := (mask mid.heap own.keys).keys∪(remaining∪images c m)
  have bound : protect trash upper⊆union_ := by
    rw [protect,show upper=remaining∪(images c m∪surround before frame) from rfl,
      ←Finset.union_assoc remaining,Finset.union_comm _ (surround _ _),←Finset.union_assoc trash.toFinset]
    exact Finset.union_subset_union sub (Finset.Subset.refl _)
  obtain ⟨st_,desk⟩ := setup start_ state eq old stable
  have active := desk.valid.joint.allocated _ ((st_.growth_.active _).mpr (Or.inr start_.writable.active))
  rw [st_.growth_.address _ start_.writable.active] at active
  obtain ⟨_,_,hd,_,_,_,_,div⟩ := made.made
  obtain ⟨exch,blank,rest⟩ := exchange_twins desk.valid.joint desk.public_ active start_.stage.reserved.private_
    start_.stage.reserved.physical.header safe div.twins div.higher_
  have held : Preserves source (mask v.heap {p,hd}) :=
    fun _ _ rd => rest _ _ (start_.stage.payload _ _ rd)
  have plain := masked_keep (h:=v.heap) (k:=v.heap) (fun _ _ rd => rd) bound
  refine ⟨st_,desk.exchange exch,start_.frame_off.mono_left sub,?_,hd,
    (blank.hideSource held).relocate (masked_keep plain (Finset.Subset.refl _)) (fun _ _ hit => hit)⟩
  have allowed := Payload.kept clear.source_
  rw [masked,mask_keys] at allowed
  let z := bottom c x height nodeX
  intro j row rd
  obtain ⟨inner,off⟩ := Finset.mem_sdiff.mp (allowed (Finmap.mem_of_lookup_eq_some rd))
  have mem := Payload.kept ((layout_ z.1).subset _ _) inner
  apply plain
  rw [lookup_mask _ (show j∉union_ by
    simp only [union_,mask_keys,Finset.mem_union,Finset.mem_sdiff]
    simp only [Finset.mem_union] at off
    tauto)]
  exact mask_keep _ _ _ _ (held _ _ rd)

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
