module

public import DCH.Hull.ChartBucketRisePatchMapGuard
import Mathlib.Tactic

/-! Re-observe the same native repack with a stronger projected child list and a read mask covering every ancestor. -/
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

theorem Begun.fit_page
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (eq : before.heap=own ∪ frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (keys : Preserves source (frozen c m own))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (apart : let z := bottom c x height nodeX
      Separate c own source fb z (layout_ z.1) remaining)
    (fit_ : BottomEdit c post b own epoch fb height nodeX layout_ x mid r u v (remaining∪images c m) l)
    {time space} (call : Up.fit.Runs u v time space) :
    let z := bottom c x height nodeX
    ∃r' j ord nav side lo hi root,
      FitPage c post b epoch fb x z (order c x (height+1) nodeX) (layout_ z.1) r' u v
        (guardedArea c m own mid remaining) l j ord nav side lo hi root := by
  obtain ⟨r',prep,map_,guard_⟩ := start_.map_guard eq old keys input (apart.protected start_.writable old keys)
  obtain ⟨_,_,_,top⟩ := start_.stack
  obtain ⟨v',l',j,ord,nav,side,L,H,R,eq',length,packed_,run,built⟩ :=
    splice_runs prep top.page top.arity _ start_.stage.reserved.physical.contents fit_.room start_.checked.cached
  obtain rfl := PairPage.identical call run
  obtain ⟨_,_,_,_,_,_,_,one⟩ := fit_.made
  obtain rfl := BTree.Growth.one.inj (eq'.symm.trans one.outcome)
  have vis := shield_splice prep top.page top.arity packed_ guard_.wired guard_.safe run
  exact ⟨r',j,ord,nav,side,L,H,R,prep,guard_,map_,eq',length,packed_,built,vis.1,vis.2⟩

theorem mask_both
    (keep : Preserves (mask h B) k)
    (inside : B∪images c m⊆A) :
    Preserves (mask h A) (mask k (images c m)) := by
  have pass := NavigationSpliceRepack.hide keep (images c m).toList
  change Preserves (mask (mask h B) (images c m)) (mask k (images c m)) at pass
  rw [mask_union] at pass
  exact fun _ _ rd => pass _ _ (mask_subset inside h _ _ rd)

theorem area_inside
    (less : images post b⊆images c m) :
    (remaining∪(mask mid.heap own.keys).keys)∪images post b ⊆ guardedArea c m own mid remaining := by
  rw [guardedArea,Finset.union_comm remaining,Finset.union_assoc]
  exact Finset.union_subset_union (Finset.Subset.refl _)
    (Finset.union_subset_union (Finset.Subset.refl _) less)

theorem mask_store (keep : Preserves (mask h B) k) (inside : B∪images c m⊆A)
    (a : Layout) (p : ℕ) :
    Preserves (masked a p h A) (masked a p k (images c m)) := by
  have pass := a.mono p (mask_both keep inside)
  rw [show masked a p h A=a.kept p (mask h A) by rw [kept_eq,masked,kept_eq,mask_union,mask_union,Finset.union_comm],
    show masked a p k (images c m)=a.kept p (mask k (images c m)) by
      rw [kept_eq,masked,kept_eq,mask_union,mask_union,Finset.union_comm]]
  exact pass

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
