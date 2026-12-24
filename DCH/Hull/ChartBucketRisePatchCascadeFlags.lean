module

public import DCH.Hull.ChartBucketRisePatchCascadeDispatch
import Mathlib.Tactic

/-! Two registers distinguish a pending pair from a fitting repair and indicate whether a further split is possible. -/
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

def pairFlag : Split.Log.Code := .seq (assign (.clear 54)) markStack
def oneFlag : Split.Log.Code := .seq (set 54 1) (set 55 1)
def flaggedPair (u : Split.Log.Mem) := marked (u.put 54 .nil)
def flaggedOne (u : Split.Log.Mem) := (u.put 54 (.scalar 1)).put 55 (.scalar 1)

def pairGuard : Comparison 63 := .equal 54 61
def Unresolved (c : Config) (fb : Row) (x : Leaf) (first j n : ℕ) (t : Tier (n+1))
    (upper : Finset ℕ) (trash : List ℕ) (stack : List Record) (u : Split.Log.Mem) :=
  Waiting c fb x first j n t upper trash stack u ∧ pairGuard.target u=some true ∧
    u.reg 55=flagWord (u.reg 56)

def Resolved (c : Config) (fb : Row) (x : Leaf) (first j n : ℕ) (t : Tier (n+1))
    (upper : Finset ℕ) (trash : List ℕ) (stack : List Record) (u : Split.Log.Mem) :=
  Settling c fb x first j n t upper trash stack u ∧ pairGuard.target u=some false ∧
    testStack.target u=some false

def Result (c : Config) (fb : Row) (x : Leaf) (first j n : ℕ) (t : Tier (n+1))
    (upper : Finset ℕ) (trash : List ℕ) (stack : List Record) (u : Split.Log.Mem) (descriptor : ℕ) :=
  Resolved c fb x first j n t upper trash stack u ∨ Unresolved c fb x first j n t upper trash stack u ∧
    u.reg 1=.ptr descriptor

theorem Waiting.flag
    (old : Waiting c fb x first j height nodeX above trash stack u) :
    (pairFlag.code 62).Runs u (flaggedPair u) 4 u.size ∧
    Unresolved c fb x first j height nodeX above trash stack (flaggedPair u) := by
  obtain ⟨f,l,r,p,d,e,ready,pins,log⟩ := old
  have script : pairFlag.exec u=some (flaggedPair u) := by
    change markStack.exec (u.put 54 .nil)=_
    exact markStack_exec (u:=u.put 54 .nil) ready.pending.zero
  have pending : Suspended c (flaggedPair u) trash stack :=
    ⟨ready.pending.raw,ready.pending.cleanup,ready.pending.head,ready.pending.zero⟩
  refine ⟨(pairFlag.sound 62 script).1,⟨f,l,r,p,d,e,⟨ready.growth_,ready.same,ready.left_,ready.right_,
    ready.first_,ready.second_,pending,ready.agree,ready.low,ready.high⟩,
    ⟨pins.left,pins.right,pins.degree_⟩,log⟩,?_,rfl⟩
  simp [pairGuard,Comparison.target,flaggedPair,marked,Store.put,ready.pending.zero]

theorem Settling.flag
    (old : Settling c fb x first j height nodeX above trash stack u) :
    (oneFlag.code 62).Runs u (flaggedOne u) 3 u.size ∧
    Resolved c fb x first j height nodeX above trash stack (flaggedOne u) := by
  obtain ⟨f,⟨y,ready⟩,p,agree,log⟩ := old
  have script : oneFlag.exec u=some (flaggedOne u) := rfl
  have pending : Suspended c (flaggedOne u) trash stack :=
    ⟨ready.pending.raw,ready.pending.cleanup,ready.pending.head,ready.pending.zero⟩
  refine ⟨(oneFlag.sound 62 script).1,⟨f,⟨y,ready.growth_,ready.same,ready.page_,ready.effect,pending,
    ready.ready⟩,p,agree,log⟩,?_,?_⟩ <;>
    simp [pairGuard,testStack,Comparison.target,flaggedOne,Store.put,ready.pending.zero]


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
