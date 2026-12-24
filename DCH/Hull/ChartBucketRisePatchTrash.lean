module

public import DCH.Hull.ChartBucketRisePatchSweep
import Mathlib.Tactic

/-! Recover the unique path spine and top marker from the actual arrival and bottom edit. Neither address nor cardinality is supplied by a caller. -/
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

theorem thread_unique {e : RecordFields.Extra 2} {xs ys : List ℕ} {w : Word}
    (l : Arena.Thread e w xs .nil) (r : Arena.Thread e w ys .nil)
    (eq : Arena.front xs .nil=Arena.front ys .nil) : xs=ys := by
  induction xs generalizing w ys with
  | nil => cases ys <;> simp_all
  | cons i xs ih =>
    cases ys with
    | nil => simp at eq
    | cons j ys =>
      have same := Word.ptr.inj eq
      subst j
      exact congrArg (List.cons i) (ih l.2.2 r.2.2 (l.2.1.symm.trans r.2.1))

theorem Fixed.anchor
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (made : let z := bottom c x height nodeX
      Fixed c post epoch fb x z (order c x (height+1) nodeX) (layout_ z.1) r u v (b (c.page z.1)) A)
    (susp : Suspended c v trash stack) :
    AnchorLive v trash (fresh before.heap) ∧
      trash.toFinset=mid.heap.keys\(Insert.insert (fresh before.heap) before.heap.keys) ∧
      trash.length=Seek.count c x (height+1) nodeX := by
  obtain ⟨_,_,_,pass,_⟩ := Fixed.ancestors start_ state eq degree_ made
  obtain ⟨xs,managed,count,head,_,saved,same,live⟩ := start_.reached.trash
  obtain ⟨_,allocate_⟩ := start_.enrolled
  have sub : own.keys ⊆ before.heap.keys := Payload.kept (by rw [eq];exact First.retain _ _)
  have move : ∀i∈xs,v.heap.lookup i=mid.heap.lookup i := by
    intro i hi
    obtain ⟨mem,absent⟩ := Finset.mem_sdiff.mp (same ▸ List.mem_toFinset.mpr hi)
    have off : i∉own.keys := fun hit => absent (Finset.mem_insert_of_mem (sub hit))
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp mem
    exact (pass _ _ ((lookup_mask _ off).trans rd)).trans rd.symm
  have post_ := NavigationRetirement.Managed.move managed move
  have first_ : v.reg 60=Arena.front xs .nil := by
    rw [made.saved 60 (by decide),start_.returned.saved.2.2.1]
    exact (Up.take_reg afterW extra 32).trans ((allocate_.saved 32 (by decide) (by decide)).trans head)
  have ident := thread_unique susp.cleanup.thread post_.thread (susp.head.symm.trans first_)
  subst xs
  refine ⟨⟨?_,?_⟩,same,count⟩
  · rw [made.saved 59 (by decide),start_.returned.saved.2.1]
    exact (Up.take_reg afterW extra 23).trans ((allocate_.saved 23 (by decide) (by decide)).trans saved)
  · rw [clean,mask_keys,same]
    refine Finset.mem_sdiff.mpr ⟨Payload.kept pass ?_,by simp⟩
    rw [mask_keys]
    exact Finset.mem_sdiff.mpr ⟨live,fun hit => fresh_free before.heap (sub hit)⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
