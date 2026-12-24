module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericCompact
public import DCH.Hull.ChartBucketRisePatchCascadeRelease
import Mathlib.Tactic

/-! Match the list-cell descriptors to the pointed-to records of all siblings and the two new children. -/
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
  {cell : Cell} {depth : ℕ} {sl sr : Entries} {other_ desc hdr : ℕ} {ol nl or_ nr : List ℕ}
open Numeric (Duplex)

theorem restricted_link
    (old : Held (Arena.project h) elem.data 3 (.ptr d))
    (sub : Kept base (Arena.project h))
    (bound : Bounds id slots fb c.tag base elem) :
    Held base elem.data 3 (.ptr d) := by
  obtain ⟨r,i,read,link,_⟩ := bound.indexed _ List.mem_cons_self
  have ptr : Held (Arena.project h) elem.data 3 (.ptr i) := ⟨r,sub _ _ read,link⟩
  obtain rfl := Word.ptr.inj (Carry.field_unique ptr old)
  exact ⟨_,read,link⟩

theorem sibling_links {ls : List Cell} {es : List Element}
    (edges : List.Forall₂ (Edge c m h fb (c.page parent.1) a) ls es)
    (sub : ∀e∈es,e∈siblings c x height parent)
    (panel : Backed c m fb h x height parent a f_ pin_ A src_ changed_ remaining above barrier)
    (keep : Preserves (mask h changed_) k) :
    Numeric.Pointers (region k (remaining∪excluded c m barrier)) ls es := by
  let used := remaining∪excluded c m barrier
  have small : Kept (sheltered h changed_ used) (Arena.project h) :=
    fun _ _ rd => region_kept _ _ _ _ (Patch.trim _ _ rd)
  have transport : Kept (sheltered h changed_ used) (region k used) :=
    fun _ _ rd => Patch.trim _ _ (sheltered_lift keep _ _ _ rd)
  induction edges with
  | nil => exact .nil
  | @cons a b l r rel _ ih =>
    have before_ := restricted_link (c:=c) rel.1 small (panel.references b (sub b List.mem_cons_self))
    exact .cons (before_.mono transport) (ih fun _ m => sub _ (.tail _ m))

theorem cut_length {cells_ : List Cell}
    (uniq : (cells_.map Cell.descriptor).Nodup)
    (cut : cells_=ls++cell::rs)
    (where_ : d=cell.descriptor) :
    (cells_.map Cell.descriptor).idxOf d=ls.length := by
  rw [cut,List.map_append,List.map_cons] at uniq ⊢
  have free : d∉ls.map Cell.descriptor := fun hit =>
    (List.nodup_append.mp uniq).2.2 _ hit _ List.mem_cons_self where_
  rw [List.idxOf_append_of_notMem free,where_,List.idxOf_cons_self,List.length_map,Nat.add_zero]

theorem parent_links
    (data : Data c m h source fb first height parent a)
    (desc : Held (Arena.project h) (c.page (Carry.child c x (height+1) parent).1) 3 (.ptr d))
    (panel : Backed c m fb h x height parent a f_ pin_ A src_ changed_ remaining above barrier)
    (keep : Preserves (mask h changed_) (clean u.heap trash))
    (offer : Deferred c fb x first parent.1 height (Carry.child c x (height+1) parent) lhs rhs page
      (remaining∪excluded c m barrier) trash (Carry.frame c x (height+1) parent::stack) u d de)
    (pins : ReturnPins c page u height lhs rhs d de)
    (cut : a.children=ls++cell::rs) (link : d=cell.descriptor)
    (stay : Preserves (a.kept (c.page parent.1) u.heap) k)
    (j : ℕ) :
    Numeric.Pointers (Arena.project k) (newCells ls cell rs d de j)
      (sequence (namedFocus c c.page x (height+1) parent) (key c page (height+1) lhs) (key c page (height+1) rhs)) := by
  obtain ⟨left,at_,right,cut',pre,entry_,suf⟩ := locate data x (fun _ _ => rfl)
  have same : d=at_.descriptor := Word.ptr.inj (Carry.field_unique desc entry_.1)
  have size := (cut_length data.distinct cut link).symm.trans (cut_length data.distinct cut' same)
  obtain ⟨rfl,both⟩ := List.append_inj (cut.symm.trans cut') size
  obtain ⟨rfl,rfl⟩ := List.cons.inj both
  have first_ := sibling_links pre (fun _ h => List.mem_append_left _ h) panel keep
  have last_ := sibling_links suf (fun _ h => List.mem_append_right _ h) panel keep
  have kept_ : Kept (region (clean u.heap trash) (remaining∪excluded c m barrier))
      (Arena.project u.heap) := fun i v rd => view_kept _ _ i v (region_kept _ _ _ _ rd)
  have lo := restricted_link (c:=c) pins.left kept_ offer.low
  have hi := restricted_link (c:=c) pins.right kept_ offer.high
  have now := panel.promote keep
  have sub : (a.mask (c.page parent.1)).toFinset⊆remaining∪excluded c m barrier := by
    rw [←now.current.page_]
    exact fun _ hit => Finset.mem_union_left _ (now.covers (Finset.mem_insert_of_mem hit))
  have small := masked_region (h:=u.heap) (trash:=trash) sub now.current.future
  have to_k : Kept (region (clean u.heap trash) (remaining∪excluded c m barrier))
      (Arena.project k) := fun _ _ rd => NavigationSpliceRepack.projected stay _ _
        (NavigationSpliceRepack.projected (mask_keep _ _) _ _ (small _ _ rd))
  exact Carry.append_tips (first_.imp (fun _ _ edge => edge.mono to_k))
    (.cons (lo.mono to_k) (.cons (hi.mono to_k) (last_.imp (fun _ _ edge => edge.mono to_k))))

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
