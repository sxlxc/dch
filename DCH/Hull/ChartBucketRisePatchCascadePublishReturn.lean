module

public import DCH.Hull.ChartBucketRisePatchCascadePublishSpace
import Mathlib.Tactic

/-! Reconcile the frames, registry, and split estimates at the command boundary. Historical work does not multiply the reserved fleet space. -/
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


namespace Publish
open Sentinels.Symbolic (nodes powers self writeRoots publish)
open SymbolicPath (cache_map contexts well_map cluster cluster_middle)
variable {n : ℕ} {t : Tier n} {v₀ : Tier (n+1)}
  {G H : Tier n → Prop} {g₀ g₁ : ℕ→Sentinels.Symbolic.Site}
  {gr : Carry.Results n} {rows : List ℕ}
  {shelf : Sentinels.Symbolic.Store (Tier n)}

variable {batch : Sentinels.Symbolic.Batch n} {wr : List Sentinels.Symbolic.Site}
    {fresh_ addr : ℕ} {valid : List ℕ}

variable {hasRoot : Bool} {requested : List ℕ} {marks : ℕ→ℕ}
def allowance (c : Config) (epoch : Epoch) (x : Leaf) := 60109*keyTime c epoch x+41431

structure Complete (M : ℕ) (c P : Config) (m b : Fleet) (epoch : Epoch) (x : Leaf) (fb : Row)
    (source frame h : Rows 6) (t : Device) (time : ℕ) : Prop where
  root : t.reg (slot_ 0)=P.root
  executed : Ancestor.Executed c P b epoch x fb source frame h t.heap (t.reg (slot_ 1))
  bill : Rise.Charged M c P epoch x m b time (36+37*keyTime c epoch x)
  space : P.space t.heap b≤c.space h m+allowance c epoch x

theorem final_space
    (queued : Queued c P m b epoch x fb source frame own dst w)
    (keep : Preserves frame k)
    (ret : Split.Log.Returned P epoch x (frozen P b (mask dst.heap frame.keys)) fb w
      (mask dst.heap frame.keys) (mask k frame.keys) b b') :
    P.space k b'≤P.space dst.heap b := by
  have small := ret.space
  obtain ⟨eq,dis⟩ := extracted keep
  obtain ⟨before,apart⟩ := extracted queued.caller
  conv_lhs => rw [eq,First.room ret.archive dis]
  conv_rhs => rw [before,First.room queued.archive apart]
  omega

theorem return_runs
    (compareTime : NavigationCompare.clock=M)
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (done : Filed c post P m b b' epoch fb x height nodeX v dst frame source u.heap page hasRoot)
    (tree_ : StoredTree c m own source epoch fb ids layout_ marks height nodeX)
    (large : 256≤c.exponent)
    (logical : Packet.Current c epoch)
    (old : Endpoint c m before.heap frame epoch fb source w)
    (baseEq : mask before.heap frame.keys=own)
    (size : dst.size≤Entry.room before c epoch x)
    (state : Staged c P epoch x dst n v₀)
    (view_ : Lit post P (mask (mask v.heap frame.keys) (images post b)) fb (n+1) v₀)
    (pages : Placed (reopen P v₀.1) b' (mask dst.heap frame.keys) source (Split.staged c epoch x) fb)
    (e : Fin width_→Word) :
    ∃t next time,history.Runs (dst.extend e) t time
      (c.space before.heap m+allowance c epoch x+Buckets.spare c) ∧
      Complete M c (reopen P v₀.1) m next epoch x fb source frame before.heap t time := by
  let cfg := reopen P v₀.1
  have original := old.archive
  rw [baseEq] at original
  have eq := (extracted old.keep).1
  rw [baseEq] at eq
  obtain ⟨s,queued⟩ := queue start_ done tree_ original eq state view_
  obtain ⟨t,next,time,call,root_,side,keep,lines,ret,bill⟩ := history_runs compareTime large logical queued e
  have same : Split.changed cfg epoch x=Split.changed c epoch x := (book_after start_ done).same
  have stages : Split.staged cfg epoch x=Split.staged c epoch x := by unfold Split.staged;rw [same]
  rw [←stages] at pages
  have ran := queued.executed pages old.archive baseEq (prior_pages start_ done _) keep lines ret
  have bound : cfg.space dst.heap b'+(Split.changed cfg epoch x).events.length≤
      c.space before.heap m+allowance c epoch x := by
    rw [Entry.room_eq] at size
    have cost := stage_space start_ done eq original tree_
    rw [same]
    have cut_ := short (x:=x) tree_
    change P.space dst.heap b'+_≤_
    unfold allowance;omega
  have final_ := final_space queued keep ret
  exact ⟨t,next,_,call.mono le_rfl (Nat.add_le_add bound (le_of_eq
    (by unfold Buckets.spare;rw [queued.cont.exponent]))),root_,by rw [side];exact ran,
    charge queued tree_ large bill,final_.trans (le_trans (Nat.le_add_right ..) bound)⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
