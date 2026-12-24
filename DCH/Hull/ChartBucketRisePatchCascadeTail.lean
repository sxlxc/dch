module

public import DCH.Hull.ChartBucketRisePatchCascadeStart
import Mathlib.Tactic

/-! When a parent absorbs the pair, all remaining ancestors propagate a single child and the split list stays unchanged. -/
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

theorem plain_tail
    (stock : Stock c m fb h layout_ x first barrier n₀ origin j changed_ remaining stack height finalTree final_)
    (out : (growth c x first j (n₀+1) origin).result=.one updated) :
    (growth c x first first (height+1) finalTree).events=(growth c x first j (n₀+1) origin).events ∧
      (growth c x first first (height+1) finalTree).fresh=(growth c x first j (n₀+1) origin).fresh ∧
      Carry.cost c x first j (n₀+1) origin≤Carry.cost c x first first (height+1) finalTree := by
  induction stock with
  | root => exact ⟨rfl,rfl,le_rfl⟩
  | @up n parent j W R N fs height t final_ f p A src_ panel rest ih =>
    have eq := growth_one out j
    have result : (growth c x first j (n+2) parent).result=
        .one (updatedParent c x n parent updated) := by rw [eq]
    obtain ⟨events,fresh_,clock⟩ := ih result
    rw [eq] at events fresh_
    exact ⟨events,fresh_,le_trans (le_trans (Nat.le_add_right ..) (Carry.delta _ _ _ _ _ _)) clock⟩

theorem after_sweep
    (keep : Preserves (mask (clean u.heap trash) (remaining∪surround before frame))
      (mask dst.heap frame.keys)) :
    Preserves (visible u.heap trash (remaining∪excluded c m (surround before frame)))
      (mask dst.heap (frame.keys∪images c m)) := by
  have pass := masked_keep keep (Finset.Subset.refl (images c m))
  rw [visible,protect,excluded,Finset.union_comm (images c m),←Finset.union_assoc remaining]
  rw [clean,mask_union,mask_union,mask_union] at pass
  exact pass

structure LogAt (c : Config) (m : Fleet) (fb : Row) (x : Leaf) (first : ℕ)
    (height : ℕ) (finalTree : Tier (height+1)) (dst : Split.Log.Mem) (frame : Rows 6)
    (page : ℕ→ℕ) (cursor : Word) : Prop where
  agree : Agree c first page
  fresh_ : Carry.Fresh first (height+1) (growth c x first first (height+1) finalTree)
  raw : Raw page c.tag (mask dst.heap (frame.keys∪images c m)) fb (dst.reg 57) cursor
      (growth c x first first (height+1) finalTree).events

def Placed (c : Config) (m : Fleet) (fb : Row) (x : Leaf) (first : ℕ)
    (height : ℕ) (finalTree : Tier (height+1)) (dst : Split.Log.Mem) (frame : Rows 6) :=
  ∃y page cursor,(growth c x first first (height+1) finalTree).result=.one y ∧ y.1=finalTree.1 ∧
    dst.reg 45=.ptr (page y.1) ∧ LogAt c m fb x first height finalTree dst frame page cursor

theorem finish_single
    (stock : Stock c m fb (clean u.heap trash) layout_ x first (surround before frame) n₀ origin j changed_ remaining stack height finalTree final_)
    (closed : Settling c fb x first j n₀ origin (remaining∪excluded c m (surround before frame)) trash stack u)
    (anchor : AnchorLive u trash (fresh before.heap))
    (live : LivePages c)
    (outside : ∀i,c.active i → c.page i∉surround before frame)
    (early : finalTree.1<first) :
    ∃dst time,finish.Runs u dst time u.size ∧ time+60000*Carry.cost c x first j (n₀+1) origin≤
      60000*Carry.cost c x first first (height+1) finalTree+4*trash.length+15 ∧
      Placed c m fb x first height finalTree dst frame := by
  obtain ⟨fresh_,⟨updated,one⟩,page,agree,log⟩ := closed
  have fwd : Forward c fb (clean u.heap trash) c.page x first j n₀ origin updated changed_
      (remaining∪excluded c m (surround before frame)) trash stack u :=
    ⟨one.growth_,one.same,one.page_,⟨rfl,rfl,fun _ _ => rfl⟩,one.pending,one.ready⟩
  obtain ⟨dst,y,time,go,charge,done,_,keep,_⟩ := stock.finish_runs fwd anchor live outside
  obtain ⟨events,freshEq,clock⟩ := plain_tail stock fwd.growth_
  refine ⟨dst,time,go,by omega,y,page,.ptr (page origin.1),done.outcome,done.root_.symm,
    done.page_.trans (congrArg Word.ptr (agree _ (done.root_ ▸ early)).symm),agree,?_,?_⟩
  · refine ⟨by rw [freshEq];exact fresh_.later,?_⟩
    rw [events,freshEq]
    exact fresh_.below
  · rw [done.log,events]
    exact log.mono (after_sweep keep)


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
