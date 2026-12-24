module

public import DCH.Hull.ChartBucketRisePatchStockTrace
import Mathlib.Tactic

/-! Couple the richer ancestor receipts to the original charged climb and scratch reclamation by machine determinism. -/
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

theorem Drained.surround
    (before : Seek.Full) (frame : Rows 6)
    (tidy : Drained v dst trash (fresh before.heap)) :
    Preserves (mask (clean v.heap trash) (surround before frame)) (mask dst.heap frame.keys) := by
  intro i row rd
  rw [mask_lookup] at rd
  split at rd
  · contradiction
  rename_i away
  simp only [Ancestor.surround,Finset.mem_insert,not_or] at away
  rw [lookup_mask _ away.2,tidy.heap,Finmap.lookup_erase_ne away.1]
  exact rd

def Resumed (c : Config) (m : Fleet) (fb : Row) (layout_ : ℕ→Layout) (x : Leaf)
    (n₀ : ℕ) (origin updated : Tier (n₀+1)) (remaining barrier : Finset ℕ)
    (h : Rows 6) (height : ℕ) (t y : Tier (height+1)) (k : Rows 6) :=
  Pointers c h k ∧ Preserves (mask h (remaining∪barrier)) k ∧
    Unwound c m fb k layout_ x n₀ origin updated height t y

theorem Stock.finish_runs
    (stock : Stock c m fb h layout_ x first (surround before frame)
      n₀ origin j changed_ remaining stack height finalTree final_)
    (start_ : Forward c fb h c.page x first j n₀ origin updated changed_
      (remaining∪excluded c m (surround before frame)) trash stack u)
    (anchor : AnchorLive u trash (fresh before.heap))
    (live : LivePages c)
    (outside : ∀i,c.active i → c.page i∉surround before frame) :
    ∃dst y time,finish.Runs u dst time u.size ∧
      time+40*Carry.cost c x first j (n₀+1) origin≤
        40*Carry.cost c x first first (height+1) finalTree+4*trash.length+15 ∧
      Finished c c m fb h c.page x first n₀ origin updated changed_ remaining trash stack
        (fresh before.heap) u height finalTree y final_ dst ∧
      Resumed c m fb layout_ x n₀ origin updated remaining (surround before frame)
        (clean u.heap trash) height finalTree y (mask dst.heap frame.keys) := by
  have plain := start_.shrink (B:=remaining) Finset.subset_union_left
  obtain ⟨dst,y,time,go,charge,done⟩ := Ancestor.finish_runs stock.levels plain anchor
  obtain ⟨v,t,_,run,_,out,_,_,saved⟩ := climb_runs stock.levels plain
  have alive : AnchorLive v trash (fresh before.heap) := by
    refine ⟨(saved 59 (by decide)).trans anchor.cursor,?_⟩
    rw [out.effect.shape,←plain.effect.shape];exact anchor.held
  obtain ⟨dst',sweep,tidy⟩ := drain_runs out.pending alive
  obtain ⟨z,y',_,_,ascent,strong,observe⟩ := stock.observe start_.mark rfl live outside
  have extra := Routine.seq_runs 62 (markStack.sound 62 (markStack_exec start_.pending.zero)).1 ascent
  obtain rfl := PairPage.identical run (show climb.Runs u z _ _ from extra)
  obtain rfl := BTree.Growth.one.inj (strong.growth_.symm.trans done.outcome)
  obtain rfl := PairPage.identical go (Routine.seq_runs 62 run sweep)
  exact ⟨_,_,_,go,charge,done,observe _ (tidy.surround before frame)⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
