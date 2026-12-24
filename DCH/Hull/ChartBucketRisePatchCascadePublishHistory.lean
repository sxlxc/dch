module

public import DCH.Hull.ChartBucketRisePatchCascadePublishQueue
import Mathlib.Tactic

/-! Invoke the existing history pass directly on the sibling log made on the way up. Restore the physical root and side registers and preserve caller storage. -/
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
open Split.Log (high)
def prepareHistory : Split.Log.Code := ops [
  .assignment (.copy 57 (high 0)),.assignment (.copy 58 (high 1)),
  .assignment (.copy 45 0),.read 0 1 1,.read 1 3 1]
def history : DeviceCode := .seq (slot_ 62) ((prepareHistory.code 62).bank width_)
  (RegisterMap.program Split.Log.dispatch window)

theorem prepareHistory_runs
    (pub : Queued c P m b epoch x fb source frame own dst w) :
    ∃s,(prepareHistory.code 62).Runs dst s 10 dst.size ∧
      s.heap=dst.heap ∧ s.reg (high 0)=dst.reg 57 ∧ s.reg (high 1)=dst.reg 58 ∧
      s.reg 0=P.root ∧ s.reg 1=w := by
  obtain ⟨p,ptr,⟨_,hit,target⟩,_,read,edge⟩ := pub.edge
  obtain ⟨page_,rd,rfl⟩ := LeafPage.Numeric.physical hit
  obtain ⟨head_,lk,rfl⟩ := LeafPage.Numeric.physical read
  have page : page_ 1=.ptr (b p).header := target
  have desc : head_ 3=w := edge
  let s := ((((dst.put (high 0) (dst.reg 57)).put (high 1) (dst.reg 58)).put 0 P.root).put 1
    (.ptr (b p).header)).put 1 w
  have exec : prepareHistory.exec dst=some s := by
    simp [prepareHistory,ops,Script.exec,Atom.exec,Assignment.eval,s,Store.put,high,pub.root,ptr,
      rd,page,lk,desc]
  exact ⟨s,(prepareHistory.sound 62 exec).1,rfl,rfl,rfl,rfl,rfl⟩

theorem history_runs
    (limit : NavigationCompare.clock=M) (large : 256≤c.exponent) (logical : Packet.Current c epoch)
    (pub : Queued c P m b epoch x fb source frame own dst w) (e : Fin width_→Word) :
    ∃t b' k,history.Runs (dst.extend e) t (k+11)
      (P.space dst.heap b+(Split.changed P epoch x).events.length+Buckets.spare P) ∧
      t.reg (slot_ 0)=P.root ∧ t.reg (slot_ 1)=w ∧ Preserves frame t.heap ∧ Retained P dst.heap t.heap ∧
      Split.Log.Returned P epoch x (frozen P b (mask dst.heap frame.keys)) fb w
        (mask dst.heap frame.keys) (mask t.heap frame.keys) b b' ∧
      Split.Log.estimate M P epoch x b b' k := by
  obtain ⟨s,run,eq,first,second,ptr,side⟩ := prepareHistory_runs pub
  let y := s.extend e
  let a := RegisterMap.gather window y
  have kept : Preserves (mask dst.heap frame.keys) a.heap := by
    change Preserves _ s.heap;rw [eq];exact mask_keep _ _
  have raw : Split.Log.Raw P.page P.tag (frozen P b (mask dst.heap frame.keys)) fb
      (a.reg (Split.Log.low 0)) (a.reg (Split.Log.low 1)) (Split.changed P epoch x).events := by
    unfold a y;rw [initial,initial,first,second];exact pub.raw
  have old := LeafPage.lift_archive pub.archive kept
  have ready := Split.Log.extended pub.stable kept
  obtain ⟨z,b',k,go,done,paid⟩ := Split.Log.recorded_runs limit
    (by rw [pub.cont.exponent];exact large) a x (Rise.current pub.cont logical) old ready raw
  have call := RegisterMap.runs Split.Log.dispatch window y.reg go
  unfold a at call;rw [RegisterMap.store_gather] at call
  have eq_ : a.heap=dst.heap := eq
  have space := old.index.space
  rw [eq_] at done space
  change (RegisterMap.program _ _).Runs _ _ _ (P.space a.heap b+_+_) at call
  rw [eq_] at call
  let t := RegisterMap.store window y.reg z
  have body := Routine.seq_runs (slot_ 62) ((prepareHistory.code 62).bank_runs e run) call
  obtain ⟨keep,labels,own_⟩ := Rise.recover pub.archive pub.stable pub.caller done
  refine ⟨t,b',k,body.mono (by omega) ?_,(unchanged z s e 0).trans ptr,(unchanged z s e 1).trans side,
    keep,labels,own_,paid⟩
  change dst.size≤P.space dst.heap b at space
  exact max_le (by omega) le_rfl

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
