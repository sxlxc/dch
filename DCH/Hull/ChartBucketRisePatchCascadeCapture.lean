module

public import DCH.Hull.ChartBucketRisePatchCascadeNoteFrame
import Mathlib.Tactic

/-! Read the separator from the two actual visible sibling bounds and store its upward link in the same heap. -/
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

def topEvent (j k : ℕ) (l r : Tier (k+1)) :=
  Carry.splitEvent k l.1 r.1 j l.2 r.2

theorem boundary (h : Rows 6) {d : Rows 6}
    (keep : Preserves d h)
    (support : Bounds id slots fb c.tag (Arena.project d) (key c page (height+1) nodeX)) :
    Region h d fb c.tag (page nodeX.1) 3 (Key.named c.tag nodeX.2.dir.high) ∧
    Region h d fb c.tag (page nodeX.1) 2 (Key.named c.tag nodeX.2.dir.low) := by
  obtain ⟨p,s,b,one,two,lo,hi,lk,hk,vl,vh⟩ := support.get
  have view_ := NavigationSpliceRepack.projected keep
  exact ⟨⟨p,s,b,one.mono view_,two.mono view_,hi.mono view_,hk,vh⟩,
    ⟨p,s,_,one.mono view_,two.mono view_,lo.mono view_,lk,vl⟩⟩

theorem capture
    (old : Deferred c fb x first j height nodeX lhs rhs page above trash stack u d de)
    (pins : ReturnPins c page u height lhs rhs d de)
    (live : protect trash above⊆u.heap.keys)
    (result : (growth c x first j (height+1) nodeX).events=topEvent j height lhs rhs::events)
    (tail : Raw page c.tag (visible u.heap trash above) fb (u.reg 57) (.ptr (page nodeX.1)) events) :
    ∃v,note.Runs u v 50 (u.size+2) ∧ Appended u v ∧
      Deferred c fb x first j height nodeX lhs rhs page above trash stack v d de ∧ ReturnPins c page v height lhs rhs d de ∧
      Raw page c.tag (visible v.heap trash above) fb (v.reg 57) (.ptr (page j))
      (growth c x first j (height+1) nodeX).events := by
  have support : Preserves (visible u.heap trash above) u.heap := mask_keep _ _
  have low := old.low
  have high := old.high
  rw [←visible_project] at low high
  rw [old.same] at tail
  obtain ⟨v,run,done,q,i,a,temp,raw⟩ :=
    note_runs (ev:=topEvent j height lhs rhs) (page:=page) support
      (boundary _ support low).1 (boundary _ support high).2 old.left_ old.right_
      (by rw [old.left_];exact tail)
  obtain ⟨out,pt⟩ := done.defer (Finset.subset_union_left.trans live) old pins
  refine ⟨v,run,done,out,pt,?_⟩
  rw [result]
  exact raw.mono (store_log temp live)


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
