module

public import DCH.Hull.ChartBucketRisePatchTrash
import Mathlib.Tactic

/-! Return through every pending parent and reclaim both kinds of temporary records. The remaining heap differs from its input only in the writable region. -/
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

def finish := Routine.seq 62 climb drain

structure Finished (c P : Config) (m : Fleet) (fb : Row) (h : Rows 6) (page : ℕ→ℕ) (x : Leaf)
    (first n₀ : ℕ) (origin updated : Tier (n₀+1)) (changed_ remaining : Finset ℕ)
    (trash : List ℕ) (stack : List Record) (marker_ : ℕ) (u : Split.Log.Mem)
    (height : ℕ) (t y : Tier (height+1)) (final_ : Finset ℕ) (dst : Split.Log.Mem) : Prop where
  outcome : (growth c x first first (height+1) t).result=.one y
  root_ : t.1=y.1
  page_ : dst.reg 45=.ptr (page y.1)
  log : dst.reg 57=u.reg 57
  degree_ : dst.reg 58=u.reg 58
  count : dst.size+trash.length+1=u.size
  effect : Mutation (h.erase marker_) dst.heap final_
  trace : ∃v,Forward c fb h page x first first height t y final_ ∅ trash [] v ∧
    Returns c P m fb h page x trash n₀ origin updated changed_ remaining stack (marked u) height t y final_ v ∧
    Drained v dst trash marker_

theorem erase_mutation (mu : Mutation h k final_) (marker_ : ℕ) :
    Mutation (h.erase marker_) (k.erase marker_) final_ := by
  refine ⟨by rw [Finmap.keys_erase,Finmap.keys_erase,mu.shape],?_,?_⟩
  · funext i
    by_cases same : i=marker_
    · subst i;simp [Arena.metadata]
    · simp only [Arena.metadata,Finmap.lookup_erase_ne same]
      exact congrFun mu.metadata i
  · intro i away
    by_cases same : i=marker_
    · subst i;simp
    · rw [Finmap.lookup_erase_ne same,Finmap.lookup_erase_ne same,mu.outside _ away]

theorem finish_runs
    (levels : Levels c P m fb h page x first n₀ origin j changed_ remaining stack height finalTree final_)
    (start_ : Forward c fb h page x first j n₀ origin updated changed_ remaining trash stack u)
    (live : AnchorLive u trash marker_) :
    ∃dst y time,finish.Runs u dst time u.size ∧
      time+40*Carry.cost c x first j (n₀+1) origin≤
        40*Carry.cost c x first first (height+1) finalTree+4*trash.length+15 ∧
      Finished c P m fb h page x first n₀ origin updated changed_ remaining trash stack marker_ u
        height finalTree y final_ dst := by
  obtain ⟨v,y,time,go,charge,out,trace,size,pass⟩ := climb_runs levels start_
  have alive : AnchorLive v trash marker_ := by
    refine ⟨(pass 59 (by decide)).trans live.cursor,?_⟩
    rw [out.effect.shape,←start_.effect.shape];exact live.held
  obtain ⟨dst,sweep,tidy⟩ := drain_runs out.pending alive
  have joined := Routine.seq_runs 62 go sweep
  rw [size,max_self] at joined
  refine ⟨dst,y,_,joined,by omega,out.growth_,out.same,
    (tidy.reg 45 (by decide) (by decide)).trans out.page_,
    (tidy.reg 57 (by decide) (by decide)).trans (pass 57 (by decide)),
    (tidy.reg 58 (by decide) (by decide)).trans (pass 58 (by decide)),
    tidy.count.trans size,?_,v,out,trace,tidy⟩
  rw [tidy.heap]
  exact erase_mutation out.effect _

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
