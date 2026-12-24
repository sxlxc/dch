module

public import DCH.Hull.ChartBucketRisePatchCascadeRaise
public import DCH.Hull.ChartBucketRisePatchStockRoute
import Mathlib.Tactic

/-! Complete structural insertion after the lowest split. Both exit paths reclaim the search stack and leave a resident root and log. -/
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

def endPath : Local := .branch pairGuard raiseRoot finish
def resumePath : Local := .seq 62 start endPath
def unwind : Local := .seq 62 Rise.divide resumePath

def Closed (c : Config) (m : Fleet) (fb : Row) (epoch : Epoch) (x : Leaf)
    (height : ℕ) (nodeX : Tier (height+1)) (dst : Split.Log.Mem) (frame : Rows 6) :=
  Placed c m fb x epoch.tree.fresh height nodeX dst frame ∨ Raised c m fb x epoch.tree.fresh height nodeX dst frame

theorem endPath_runs {paid : ℕ}
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (old : Archive c own m epoch (frozen c m own) fb)
    (eq : before.heap=own ∪ frame)
    (same : trash.toFinset=mid.heap.keys\(Insert.insert (fresh before.heap) before.heap.keys))
    (dis : own.Disjoint frame)
    (anchor : AnchorLive u trash (fresh before.heap))
    (halt : Halt c m fb layout_ x epoch.tree.fresh (surround before frame) trash height nodeX u paid) :
    ∃dst time,endPath.Runs u dst time (u.size+60) ∧
      time+60000*paid≤60000*Carry.cost c x epoch.tree.fresh epoch.tree.fresh (height+1) nodeX+4*trash.length+41077 ∧
      Closed c m fb epoch x height nodeX dst frame := by
  rcases halt with ⟨active,live,rfl⟩|⟨n,t,j,remaining,stack,changed_,final_,stock,done,rfl⟩
  · obtain ⟨dst,run,out⟩ := finish_double state old eq same live anchor active
    have all_ := Routine.branch_runs (P:=raiseRoot) (Q:=finish) active.2.1 run
    exact ⟨dst,_,all_.mono le_rfl (by omega),by omega,Or.inr out⟩
  obtain ⟨dst,time,run,charge,placed⟩ :=
    finish_single stock done.1 anchor (LivePages.of_archive old) (pages_outside old eq dis)
      (state.limit _ state.layers.active)
  have all_ := Routine.branch_runs (P:=raiseRoot) (Q:=finish) done.2.1 run
  exact ⟨dst,_,all_.mono le_rfl (by omega),by omega,Or.inl placed⟩

def tailCost (c : Config) (epoch : Epoch) (x : Leaf) := 60004*keyTime c epoch x+41200

theorem resumePath_runs
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (plan : Schedule c m own source epoch fb ids layout_ x height nodeX remaining (surround before frame))
    (made : BottomCut c post b own epoch fb height nodeX layout_ x mid r u v (remaining∪images c m) l k' p d)
    (live : (mask mid.heap own.keys).keys∪(remaining∪images c m)⊆v.heap.keys)
    (dis : own.Disjoint frame) (old : Archive c own m epoch (frozen c m own) fb)
    (positive : 0<degree c.exponent) :
    ∃dst,resumePath.Runs v dst (tailCost c epoch x) (v.size+tailCost c epoch x) ∧
      Closed c m fb epoch x height nodeX dst frame := by
  obtain ⟨s,time,paid,trash,go,charge,count,same,anchor,halt⟩ :=
    start_runs start_ state eq degree_ plan made live positive
  obtain ⟨dst,n,last,cost,out⟩ := endPath_runs state old eq same dis anchor halt
  have combined := Routine.seq_runs 62 go last
  have size := go.output_size
  have smaller := growth_time (x:=x) state
  have len := count.le.trans (count_le (c:=c) x state.root_)
  exact ⟨dst,combined.mono (by unfold tailCost;omega) (by unfold tailCost;omega),out⟩


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
