module

public import DCH.Hull.ChartBucketRisePatchHop
import Mathlib.Tactic

/-! Turn the temporary heap from the actual descent into an invariant of the ascent loop. Every remaining search frame is in the sweepable arena after either choice at the bottom page. -/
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


structure Suspended (c : Config) (s : Split.Log.Mem) (ids : List ℕ) (stack : List Record) : Prop where
  raw : Managed (Locate.addr c) (Arena.project s.heap) (s.heap.keys\ids.toFinset) (s.reg 56) stack
  cleanup : Arena.Managed (F:=4) s.heap ids
  head : s.reg 60=Arena.front ids .nil
  zero : s.reg 61=.nil

variable {before mid afterW : Seek.Full} {extra : Fin 16→Word} {ids : Finset ℕ} {layout_ : ℕ→Layout}
local notation "ξ" => NavigationRoute.port

theorem Fixed.suspended
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (made : let z := bottom c x height nodeX
      Fixed c post epoch fb x z (order c x (height+1) nodeX) (layout_ z.1) r u v (b (c.page z.1)) A) :
    let z := bottom c x height nodeX
    ∃next rest trash,Path c m own source epoch fb ids layout_ x 0 z next rest height nodeX ∧
      Suspended c v trash rest ∧ trash.length=Seek.count c x (height+1) nodeX := by
  obtain ⟨next,rest,logical,pass,pending⟩ := Fixed.ancestors start_ state eq degree_ made
  obtain ⟨trash,managed,count,head,zero,_,same,_⟩ := start_.reached.trash
  obtain ⟨_,allocate_⟩ := start_.enrolled
  have sub : own.keys ⊆ before.heap.keys := Payload.kept (by rw [eq];exact First.retain _ _)
  have move : ∀i∈trash,v.heap.lookup i=mid.heap.lookup i := by
    intro i hi
    obtain ⟨mem,absent⟩ := Finset.mem_sdiff.mp (same ▸ List.mem_toFinset.mpr hi)
    have off : i∉own.keys := fun hit => absent (Finset.mem_insert_of_mem (sub hit))
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp mem
    exact (pass _ _ ((lookup_mask _ off).trans rd)).trans rd.symm
  refine ⟨next,rest,trash,logical,⟨pending.shift ?_ ?_,NavigationRetirement.Managed.move managed move,
    ?_,?_⟩,count⟩
  · intro i hi away
    rw [Arena.project_keys,mask_keys] at hi
    by_contra bad
    exact (Finset.mem_sdiff.mp away).2 (by rw [same];exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi).1,bad⟩)
  · intro i hi _
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hi
    exact ((NavigationSpliceRepack.projected pass) _ _ rd).trans rd.symm
  · rw [made.saved 60 (by decide),start_.returned.saved.2.2.1]
    exact (Up.take_reg afterW extra 32).trans ((allocate_.saved 32 (by decide) (by decide)).trans head)
  · rw [made.saved 61 (by decide),start_.returned.saved.2.2.2]
    exact (Up.take_reg afterW extra 35).trans ((allocate_.saved 35 (by decide) (by decide)).trans zero)

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
