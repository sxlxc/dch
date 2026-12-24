module

public import DCH.Hull.ChartBucketRisePatchCascadeShield
import Mathlib.Tactic

/-! Prepare the real parent machine from the retained layout and the two replacement children. -/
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

structure Prepared (c : Config) (fb : Row) (s : Split.Log.Mem) (p : ℕ)
    (a : Layout) (slot_ : ResidentFleet.Slot) (A : Finset ℕ) (mark : ℕ)
    (st : Entries) (site_ : Carry.Focus) (low high : Element) (d de : ℕ)
    (ls : List Cell) (cell : Cell) (rs : List Cell) : Prop where
  physical : Storage s.heap p slot_ a
  cursor : Args s (degree c.exponent) p st.arity d de
  children : a.children=ls++cell::rs
  first_ : d=cell.descriptor
  prior : ∀q∈ls,q.descriptor≠cell.descriptor
  supplied : shieldWires s.heap fb c.tag a p A (Carry.stream ls rs d de) (sequence site_ low high)
  free : Disjoint (envelope a p mark) A
  marked : marker s.heap a.descriptor=some (.ptr mark)
  ordinary : a.ordinary.length≤1+12*st.arity
  history : a.history.length≤4+6*(3*st.arity+1)
  length : a.children.length=st.arity

theorem Prepared.measure
    (ok : Prepared c fb u p a slot A marker_ st site_ low high d de ls cell rs) :
    (sequence site_ low high).length=st.arity+1 ∧ ls.length≤st.arity := by
  have h := ok.length
  rw [ok.children,List.length_append,List.length_cons] at h
  have eq := List.Forall₂.length_eq ok.supplied
  simp only [Carry.stream,List.length_append,List.length_map,List.length_cons] at eq
  omega

theorem prepare
    (data : Data c m h source fb first height parent a)
    (desc : Held (Arena.project h) (c.page (Carry.child c x (height+1) parent).1) 3 (.ptr d))
    (panel : Backed c m fb h x height parent a f_ pin_ A src_ changed_ remaining above barrier)
    (keep : Preserves (mask h changed_) (clean u.heap trash))
    (offer : Deferred c fb x first parent.1 height (Carry.child c x (height+1) parent) lhs rhs page
      (remaining∪excluded c m barrier) trash (Carry.frame c x (height+1) parent::stack) u d de)
    (pins : ReturnPins c page u height lhs rhs d de) :
    ∃v left at_ right,
      (pull.code 62).Runs u v 18 u.size ∧ v.heap=u.heap ∧ Suspended c v trash stack ∧
      (∀i : Fin 63,57≤ i.val → v.reg i=u.reg i) ∧
      Prepared c fb v (c.page parent.1) a (m (c.page parent.1))
        (protect trash (above∪excluded c m barrier)) f_.mark
        (namedStore c c.page (height+1) parent) (namedFocus c c.page x (height+1) parent)
        (key c page (height+1) lhs) (key c page (height+1) rhs) d de left at_ right := by
  obtain ⟨ls,cell,rs,cut,link,distinct,parts⟩ := parent_wires data desc panel keep offer pins
  obtain ⟨v,go,eq,rest,ptr,saved⟩ := pull_runs offer.pending offer.first_ offer.second_ pins.degree_
  have now := panel.promote keep
  have sub : (a.mask (c.page parent.1)).toFinset⊆remaining∪excluded c m barrier := by
    rw [←now.current.page_]
    exact fun _ hit => Finset.mem_union_left _ (now.covers (Finset.mem_insert_of_mem hit))
  have small := masked_region (h:=u.heap) (trash:=trash) sub now.current.future
  refine ⟨v,ls,cell,rs,go,eq,rest,saved,⟨?_,ptr,cut,link,distinct,?_,separated now,?_,
    data.ordinary,data.history,data.length⟩⟩
  · rw [eq,←now.current.page_]
    exact now.current.reserved.physical.save (mask_keep _ _)
  · rw [eq]
    exact parts.imp (fun _ _ hi => hi.mono small)
  · rw [eq]
    have at_ := now.current.houses.mark
    rw [marker] at at_ ⊢
    obtain ⟨_,rd,ptr⟩ := Option.map_eq_some_iff.mp at_
    rw [mask_keep _ _ _ _ rd];exact congrArg some ptr

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
