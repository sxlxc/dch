module

public import DCH.Hull.ChartBucketRisePatchForward
import Mathlib.Tactic

/-! Represent the static unvisited ancestors of a single-child propagation and their dynamic publication receipts. The machine’s termination guard reads only the actual stack cursor. -/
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


def markStack : Split.Log.Code := .branch (.equal 56 61) (set 55 1) (assign (.clear 55))
def marked (u : Split.Log.Mem) := u.put 55 (flagWord (u.reg 56))
def testStack : Comparison 63 := .equal 55 61
def ascendBody := Routine.seq 62 hop (markStack.code 62)
def ascending := Routine.repeatWhile testStack 62 ascendBody
def climb := Routine.seq 62 (markStack.code 62) ascending

theorem markStack_exec (nil_ : u.reg 61=.nil) : markStack.exec u=some (marked u) := by
  by_cases last : u.reg 56=.nil <;>
    simp [markStack,Script.exec,Comparison.target,nil_,flagWord,last,marked,Merger.Physical.BridgeCode.set,assign,Atom.exec,Assignment.eval]

theorem Suspended.mark (pending : Suspended c u trash stack) : Suspended c (marked u) trash stack :=
  ⟨pending.raw,pending.cleanup,pending.head,pending.zero⟩

theorem Suspended.more (pending : Suspended c u trash (frame_::stack)) : u.reg 56 ≠ .nil := by
  obtain ⟨j,_,_,_,hd_,_⟩ := pending.pop
  rw [hd_];simp

theorem Suspended.end_ (pending : Suspended c u trash []) : u.reg 56=.nil := by
  have data := pending.raw
  generalize eq : u.reg 56=ptr at data
  cases data
  rfl

theorem Forward.mark
    (start_ : Forward c fb h page x first j n₀ origin updated changed_ remaining trash stack u) :
    Forward c fb h page x first j n₀ origin updated changed_ remaining trash stack (marked u) :=
  ⟨start_.growth_,start_.same,start_.page_,start_.effect,start_.pending.mark,start_.ready⟩

inductive Levels (c P : Config) (m : Fleet) (fb : Row) (h : Rows 6) (page : ℕ→ℕ) (x : Leaf)
    (first : ℕ) :
    (n : ℕ) → Tier (n+1) → ℕ → Finset ℕ → Finset ℕ → List Record →
      (height : ℕ) → Tier (height+1) → Finset ℕ → Prop
  | root {n : ℕ} {z : Tier (n+1)} {W} :
      Levels c P m fb h page x first n z first W ∅ [] n z W
  | up {n : ℕ} {parent : Tier (n+2)} {j : ℕ} {W R N : Finset ℕ} {fs : List Record}
      {height : ℕ} {t : Tier (height+1)} {final_ : Finset ℕ} {a f p A src_}
      (panel : Panel c P m fb h page x n parent a f p A src_ W R N)
      (rest : Levels c P m fb h page x first (n+1) parent j (raised W A f) N fs height t final_) :
      Levels c P m fb h page x first n (Carry.child c x (n+1) parent) parent.1 W R
        (Carry.frame c x (n+1) parent::fs) height t final_

inductive Returns (c P : Config) (m : Fleet) (fb : Row) (h : Rows 6) (page : ℕ→ℕ) (x : Leaf)
    (trash : List ℕ) :
    (n : ℕ) → Tier (n+1) → Tier (n+1) → Finset ℕ → Finset ℕ → List Record → Split.Log.Mem →
      (height : ℕ) → Tier (height+1) → Tier (height+1) → Finset ℕ → Split.Log.Mem → Prop
  | root {n : ℕ} {z y : Tier (n+1)} {W u} :
      Returns c P m fb h page x trash n z y W ∅ [] u n z y W u
  | up {n : ℕ} {parent : Tier (n+2)} {child_ : Tier (n+1)} {W R N : Finset ℕ} {fs : List Record}
      {height : ℕ} {t y : Tier (height+1)} {final_ : Finset ℕ} {a f p A src_ u v out_}
      (panel : Panel c P m fb h page x n parent a f p A src_ W R N)
      (after : PublishedOne c P m fb u v trash fs page x n parent a f p A
        (Carry.slot (region (clean u.heap trash) R)) (region (clean u.heap trash) R) (key c page (n+1) child_))
      (rest : Returns c P m fb h page x trash (n+1) parent (updatedParent c x n parent child_)
        (raised W A f) N fs (marked v) height t y final_ out_) :
      Returns c P m fb h page x trash n (Carry.child c x (n+1) parent) child_ W R
        (Carry.frame c x (n+1) parent::fs) u height t y final_ out_

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
