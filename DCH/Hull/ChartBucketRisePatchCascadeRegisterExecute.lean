module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterCharge
import Mathlib.Tactic

/-! Register the root exactly when the final carry is a pair. Save the log cursor before the remaining descent stack is released. -/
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

def withRoot : Local := .seq 62 raiseRoot (.seq 62 (saveParent.code 62) (enter true))
def existingRoot : Local := .seq 62 (saveParent.code 62) (.seq 62 finish (enter false))
def closeAndEnter : Local := .branch pairGuard withRoot existingRoot

def Registered (c post : Config) (m b : Fleet) (epoch : Epoch) (fb : Row) (x : Leaf) (height : ℕ)
    (nodeX : Tier (height+1)) (dst : Split.Log.Mem) (frame source after : Rows 6) :=
  ∃P b' u page hasRoot,Filed c post P m b b' epoch fb x height nodeX u dst frame source after page hasRoot

theorem closeAndEnter_runs {paid : ℕ}
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (same : trash.toFinset=mid.heap.keys\(Insert.insert (fresh before.heap) before.heap.keys))
    (st_ : Origin c post m b own epoch)
    (desk : Desk post b epoch after u.heap)
    (held : Preserves frame u.heap)
    (apart : Disjoint (trash.toFinset∪surround before frame) (post.area b))
    (old : Archive c own m epoch (frozen c m own) fb)
    (dis : own.Disjoint frame)
    (anchor : AnchorLive u trash (fresh before.heap))
    (halt : ReadyEnd c post m b own source fb layout_ x epoch.tree.fresh (surround before frame) trash height nodeX u paid) :
    ∃dst time,closeAndEnter.Runs u dst time (u.size+4*(logs c epoch x height nodeX).length+64) ∧
      time+60000*paid≤60063*Carry.cost c x epoch.tree.fresh epoch.tree.fresh (height+1) nodeX+
        4*trash.length+41150 ∧
      Registered c post m b epoch fb x height nodeX dst frame source after := by
  have len : (logs c epoch x height nodeX).length≤Carry.cost c x epoch.tree.fresh epoch.tree.fresh
      (height+1) nodeX := events_cost ..
  rcases halt with ⟨active,live,queued,rfl⟩|⟨n,t,j,remaining,stack,changed_,final_,stock,done,queued,inside,rfl⟩
  · obtain ⟨v,run,page,ready⟩ := close_double state eq same st_ desk held apart old queued live anchor active
    obtain ⟨dst,P,b',entry,receipt⟩ := register_runs (hasRoot:=true) state old st_ ready
    have size := run.output_size
    have call := Routine.seq_runs 62 run (Routine.seq_runs 62 (saveParent_runs v) entry)
    change withRoot.Runs u dst _ _ at call
    have body := Routine.branch_runs (P:=withRoot) (Q:=existingRoot) active.2.1 call
    exact ⟨dst,_,body.mono le_rfl (by omega),by omega,P,b',v,page,true,receipt⟩
  obtain ⟨v,time,run,charge,page,ready⟩ :=
    close_single state eq same st_ desk held apart dis inside queued stock done.1 anchor
      (LivePages.of_archive old) (pages_outside old eq dis) (state.limit _ state.layers.active)
  obtain ⟨dst,P,b',entry,receipt⟩ := register_runs (hasRoot:=false) state old st_ ready
  have size := run.output_size
  have call := Routine.seq_runs 62 (saveParent_runs u) (Routine.seq_runs 62 run entry)
  change existingRoot.Runs u dst _ _ at call
  have body := Routine.branch_runs (P:=withRoot) (Q:=existingRoot) done.2.1 call
  exact ⟨dst,_,body.mono le_rfl (by omega),by omega,P,b',v,page,false,receipt⟩

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
