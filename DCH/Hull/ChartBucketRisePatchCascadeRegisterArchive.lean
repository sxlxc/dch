module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterExterior
import Mathlib.Tactic

/-! The exact separator stack is readable outside all mutable storage. -/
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

theorem raw_frozen
    (joint : Joint c.registry c.extra c.pages c.page c.point h db.links m)
    (pub : Public c h)
    (log : Raw c.page c.tag (mask h (images c m)) fb w cursor events)
    (heads : ∀e∈events,∀j∈[e.old,e.sibling,e.parent],c.active j) :
    Raw c.page c.tag (frozen c m h) fb w cursor events := by
  induction events generalizing w cursor with
  | nil => exact log
  | cons e es ih =>
    obtain ⟨i,row,sep,rfl,read,left,right,parent_,ptr,cut,rest⟩ := log
    have present := heads e List.mem_cons_self
    have external : i∉images c m := by
      have mem : i∈(mask h (images c m)).keys := Finmap.mem_of_lookup_eq_some read
      rw [mask_keys] at mem
      exact (Finset.mem_sdiff.mp mem).2
    have rd := mask_keep _ _ _ _ read
    have off := record_exterior joint external rd left right (joint.allocated _ (present _ (by simp)))
      (joint.allocated _ (present _ (by simp)))
    refine ⟨i,row,sep,rfl,(lookup_mask _ off).trans rd,left,right,parent_,ptr,⟨?_,cut.2⟩,
      ih rest (fun e he => heads _ (List.mem_cons_of_mem _ he))⟩
    have shield := (Flat.closed joint pub).shield.cut cut.1
    rw [←mask_project,mask_twice (images_inside _ _)] at shield
    exact shield

theorem installed
    (old : Detached c h m epoch)
    (pub : Public c h)
    (kept : Preserves frame (frozen c m h)) :
    Tracks c m h (mask h frame.keys) ∧
    Detached c (mask h frame.keys) m epoch ∧ Public c (mask h frame.keys) := by
  have off := Payload.kept kept
  rw [frozen,mask_keys] at off
  have traced : Tracks c m h (mask h frame.keys) := by
    apply Tracks.same
    intro i hi
    exact lookup_mask _ (fun bad => (Finset.mem_sdiff.mp (off bad)).2 hi)
  refine ⟨traced,?_,traced.public_ pub⟩
  have step := traced.joint old.joint
  exact ⟨⟨⟨∅,rfl,fun _ _ rd => by simp at rd,by simp⟩,by simp [detach,Sentinels.Symbolic.Root.nodes]⟩,
      step,old.aligned,old.valid,old.distinct,old.bound⟩

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
