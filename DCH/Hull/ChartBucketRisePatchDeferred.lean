module

public import DCH.Hull.ChartBucketRisePatchCut
import Mathlib.Tactic

/-! Recover the live return path, cleanup chain and both references following a physical split. -/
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


theorem Fixed.overwrite
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame) (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (receipt : let z := bottom c x height nodeX
      Fixed c post epoch fb x z (order c x (height+1) nodeX) (layout_ z.1) r u v (b (c.page z.1))
        ((mask mid.heap own.keys).keys∪images post b))
    (susp : Suspended c v trash stack) :
    let z := bottom c x height nodeX
    AnchorLive v trash (fresh before.heap) ∧ trash.toFinset⊆(mask mid.heap own.keys).keys ∧
      Preserves (mask own (bottomRange c layout_ z)) (clean v.heap trash) := by
  let z := bottom c x height nodeX
  let a := layout_ z.1
  let ext := (mask mid.heap own.keys).keys
  obtain ⟨anchor,same,_⟩ := Fixed.anchor start_ state eq degree_ receipt susp
  have inside : trash.toFinset⊆ext := by
    have sub : own.keys⊆before.heap.keys := Payload.kept (by rw [eq];exact First.retain _ _)
    rw [same,show ext=(mask mid.heap own.keys).keys from rfl,mask_keys]
    intro i hi
    obtain ⟨hit,off⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨hit,fun bad => off (Finset.mem_insert_of_mem (sub bad))⟩
  have saved := (start_.pass eq).2
  have avoid : Preserves (mask own (bottomRange c layout_ z)) (clean v.heap trash) := by
    intro i row rd
    rw [mask_lookup] at rd
    split at rd
    · contradiction
    rename_i off
    have clean_ : i∉trash.toFinset := by
      intro hit
      have mem := inside hit
      rw [show ext=(mask mid.heap own.keys).keys from rfl,mask_keys] at mem
      exact (Finset.mem_sdiff.mp mem).2 (Finmap.mem_of_lookup_eq_some rd)
    rw [clean,lookup_mask _ clean_]
    exact receipt.outside _ _ ((a.outside _ _ (fun bad => off (List.mem_toFinset.mpr bad))).trans
      (saved _ _ rd))
  exact ⟨anchor,inside,avoid⟩

structure Deferred (c : Config) (fb : Row) (x : Leaf)
    (first j height : ℕ) (old lhs rhs : Tier (height+1)) (page : ℕ→ℕ)
    (remaining : Finset ℕ) (trash : List ℕ) (stack : List Record) (s : Split.Log.Mem)
    (d e : ℕ) : Prop where
  growth_ : (growth c x first j (height+1) old).result=.two lhs rhs
  same : old.1=lhs.1
  left_ : s.reg 47=.ptr (page lhs.1)
  right_ : s.reg 45=.ptr (page rhs.1)
  first_ : s.reg 1=.ptr d
  second_ : s.reg 2=.ptr e
  pending : Suspended c s trash stack
  agree : Agree c first page
  low : Bounds id (Carry.slot (region (clean s.heap trash) remaining))
    fb c.tag (region (clean s.heap trash) remaining) (key c page (height+1) lhs)
  high : Bounds id (Carry.slot (region (clean s.heap trash) remaining))
    fb c.tag (region (clean s.heap trash) remaining) (key c page (height+1) rhs)

def BottomCut (c post : Config) (b : Fleet) (own : Rows 6) (epoch : Epoch) (fb : Row)
    (height : ℕ) (t : Tier (height+1)) (layout_ : ℕ→Layout) (x : Leaf)
    (mid : Seek.Full) (r : Splice) (u v : Split.Log.Mem) (remaining : Finset ℕ) (l k' : Side)
    (p d : ℕ) :=
  let z := bottom c x height t
  let ext := (mask mid.heap own.keys).keys
  Cut c post epoch fb x z (order c x (height+1) t) (layout_ z.1) r u v (b (c.page z.1))
    (ext∪images post b) (ext∪remaining) l k' p d

theorem Begun.deferred
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (made : BottomCut c post b own epoch fb height nodeX layout_ x mid r u v remaining l k' p d) :
    let z := bottom c x height nodeX
    let cut := bottomRange c layout_ z
    ∃next rest trash,Path c m own source epoch fb ids layout_ x 0 z next rest height nodeX ∧
      AnchorLive v trash (fresh before.heap) ∧
      trash.length=Seek.count c x (height+1) nodeX ∧
      Preserves (mask own cut) (clean v.heap trash) ∧
      Deferred c fb x epoch.tree.fresh next 0 z (z.1,l) (epoch.tree.fresh+2,k')
        (Function.update c.page (epoch.tree.fresh+2) p) remaining trash rest v (layout_ z.1).descriptor d := by
  let z := bottom c x height nodeX
  let a := layout_ z.1
  let ext := (mask mid.heap own.keys).keys
  have cut_ : Cut c post epoch fb x z (order c x (height+1) nodeX) a r u v (b (c.page z.1))
      (ext∪images post b) (ext∪remaining) l k' p d := made
  obtain ⟨next,rest,trash,path_,susp,count⟩ := Fixed.suspended start_ state eq degree_ cut_.fixed_
  obtain ⟨anchor,inside,avoid⟩ := Fixed.overwrite start_ state eq degree_ cut_.fixed_ susp
  have dec : order c x 1 z=order c x (height+1) nodeX := by
    rw [order_aim c x 1,order_aim c x (height+1),start_.returned.focus];rfl
  have early : z.1<epoch.tree.fresh := state.limit _ start_.writable.active
  have same := Function.update_of_ne (show z.1≠epoch.tree.fresh+2 by omega) p c.page
  have less : Kept (region v.heap (ext∪remaining)) (region (clean v.heap trash) remaining) := by
    rw [region,region,clean,mask_project,mask_union]
    exact Patch.loosen _ (Finset.union_subset_union inside (Finset.Subset.refl _))
  obtain ⟨_,_,_,_,_,_,_,div⟩ := cut_.made
  refine ⟨next,rest,trash,path_,anchor,count,avoid,?_,rfl,?_,?_,div.first,div.second,susp,?_,?_,
    Carry.to_slot (cut_.high.mono less)⟩
  · rw [cut_.symbolic dec start_.entered.lessOrGreater next]
  · exact div.left.trans (congrArg Word.ptr same.symm)
  · exact div.right.trans (congrArg Word.ptr (Function.update_self (epoch.tree.fresh+2) p c.page).symm)
  · intro j hj
    exact Function.update_of_ne (by omega) _ _
  · rw [Carry.key_node,same]
    exact Carry.to_slot (cut_.low.mono less)

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
