module

public import DCH.Hull.ChartBucketRisePatchCascadePins
import Mathlib.Tactic

/-! Construct the exact sequence to be published by the parent from the frame precondition and the two returned children. -/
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


theorem exposed_siblings {ls : List Cell} {es : List Element}
    (edges : List.Forall₂ (Edge c m h fb (c.page parent.1) a) ls es)
    (sub : ∀e∈es,e∈siblings c x height parent)
    (panel : Backed c m fb h x height parent a f_ pin_ A src_ changed_ remaining above barrier)
    (keep : Preserves (mask h changed_) k) :
    List.Forall₂ (Tip fb c.tag (region k (remaining∪excluded c m barrier)))
      (ls.map Cell.descriptor) es := by
  let used := remaining∪excluded c m barrier
  have small : Kept (sheltered h changed_ used) (Arena.project h) :=
    fun _ _ rd => region_kept _ _ _ _ (Patch.trim _ _ rd)
  have transport : Kept (sheltered h changed_ used) (region k used) :=
    fun _ _ rd => Patch.trim _ _ (sheltered_lift keep _ _ _ rd)
  induction edges with
  | nil => exact .nil
  | @cons a b l r rel pairs ih =>
    have before_ := tip_of_bound (c:=c) rel.1 small (panel.references b (sub b List.mem_cons_self))
    exact .cons (before_.mono transport) (ih fun _ m => sub _ (.tail _ m))

theorem parent_wires
    (data : Data c m h source fb first height parent a)
    (desc : Held (Arena.project h) (c.page (Carry.child c x (height+1) parent).1) 3 (.ptr d))
    (panel : Backed c m fb h x height parent a f_ pin_ A src_ changed_ remaining above barrier)
    (keep : Preserves (mask h changed_) (clean u.heap trash))
    (offer : Deferred c fb x first parent.1 height (Carry.child c x (height+1) parent) lhs rhs page
      (remaining∪excluded c m barrier) trash (Carry.frame c x (height+1) parent::stack) u d de)
    (pins : ReturnPins c page u height lhs rhs d de) :
    let low := key c page (height+1) lhs
    let high := key c page (height+1) rhs
    let f := namedFocus c c.page x (height+1) parent
    ∃left at_ right,a.children=left++at_::right ∧ d=at_.descriptor ∧
      (∀cell∈left,cell.descriptor≠at_.descriptor) ∧
      List.Forall₂ (Tip fb c.tag (region (clean u.heap trash) (remaining∪excluded c m barrier)))
        (Carry.stream left right d de) (sequence f low high) := by
  obtain ⟨left,at_,right,cut,pre,entry_,suf⟩ := locate data x (fun _ _ => rfl)
  have link : d=at_.descriptor := Word.ptr.inj (Carry.field_unique desc entry_.1)
  have first_ := exposed_siblings pre (fun _ h => List.mem_append_left _ h) panel keep
  have last_ := exposed_siblings suf (fun _ h => List.mem_append_right _ h) panel keep
  have kept_ : Kept (region (clean u.heap trash) (remaining∪excluded c m barrier))
      (Arena.project u.heap) := fun i v rd => view_kept _ _ i v (region_kept _ _ _ _ rd)
  have lo := tip_of_bound (c:=c) pins.left kept_ offer.low
  have hi := tip_of_bound (c:=c) pins.right kept_ offer.high
  refine ⟨left,at_,right,cut,link,?_,Carry.append_tips first_ (.cons lo (.cons hi last_))⟩
  have nd := data.distinct
  rw [cut,List.map_append,List.map_cons,List.nodup_append] at nd
  intro cell mem
  exact nd.2.2 _ (List.mem_map_of_mem mem) _ List.mem_cons_self

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
