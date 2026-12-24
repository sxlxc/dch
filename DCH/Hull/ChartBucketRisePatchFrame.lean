module

public import DCH.Hull.ChartBucketRisePatchDirect
import Mathlib.Tactic

/-! Exact caller-frame and source preservation for the machine call. Temporary storage is absent from the retained-space inequality, independent of search depth. -/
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

theorem Returns.cover {y : Tier (height+1)}
    (done : Returns c P m fb h page x trash n₀ origin updated changed_ remaining stack u
      height finalTree y final_ v) :
    final_ ⊆ changed_ ∪ remaining := by
  induction done with
  | root => exact Finset.subset_union_left
  | up panel _ _ ih =>
    refine ih.trans (Finset.union_subset (Finset.union_subset Finset.subset_union_left ?_) ?_)
    · intro i hi
      refine Finset.mem_union_right _ (panel.room ?_)
      rcases Finset.mem_union.mp hi with arg|arg
      · exact Finset.mem_union_right _ arg
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ arg)
    · exact panel.future.trans Finset.subset_union_right

def touched (c : Config) (layout_ : ℕ→Layout) (z : Parent) (remaining : Finset ℕ) :=
  bottomRange c layout_ z ∪ remaining

structure Reclaimed (c : Config) (own frame source : Rows 6) (epoch : Epoch) (x : Leaf)
    (z : Parent) (layout_ : ℕ→Layout) (remaining : Finset ℕ) (h k : Rows 6) : Prop where
  pass : Preserves (mask h (touched c layout_ z remaining)) k
  frame_ : Preserves frame k
  keys : Preserves source (mask k frame.keys)
  bounded : let a := layout_ z.1
    ∃l ord nav,(fixed c epoch x z (order c x 1 z))=.one l ∧
      ord≤1+12*l.arity ∧ nav≤4+6*NavigationTraversal.count (namedSide c l).dir ∧
      k.keys.card+a.ordinary.length+a.history.length≤h.keys.card+12+ord+nav
  within : touched c layout_ z remaining⊆own.keys

theorem Ascended.reclaim {y : Tier (height+1)}
    (made : Ascended c post m b own epoch fb height nodeX y layout_ x before mid r u dst remaining)
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (apart : let z := bottom c x height nodeX
      Separate c own source fb z (layout_ z.1) remaining) :
    Reclaimed c own frame source epoch x (bottom c x height nodeX) layout_ remaining before.heap dst.heap := by
  let z := bottom c x height nodeX
  let a := layout_ z.1
  let area := touched c layout_ z remaining
  obtain ⟨v,l,stack,trash,final_,small_,susp,_,count,ready⟩ := made.trace
  obtain ⟨_,_,trace,_⟩ := ready.trace
  obtain ⟨_,same,_⟩ := Fixed.anchor start_ state eq degree_ small_.fixed susp
  have carry : Preserves before.heap u.heap := by
    rw [start_.returned.heap]
    exact start_.entered.preserved
  have pass : Preserves (mask before.heap area) dst.heap := by
    intro i row rd
    rw [mask_lookup] at rd
    split at rd
    · contradiction
    rename_i off
    have seen := Finmap.mem_of_lookup_eq_some rd
    have ne : i≠fresh before.heap := fun eq => fresh_free _ (eq ▸ seen)
    have clear : i∉trash.toFinset := by
      rw [same]
      exact fun hit => (Finset.mem_sdiff.mp hit).2 (Finset.mem_insert_of_mem seen)
    have away : i∉a.mask (c.page z.1) :=
      fun bad => off (Finset.mem_union_left _ (List.mem_toFinset.mpr bad))
    rw [ready.effect.outside i (fun bad => off (trace.cover bad)),Finmap.lookup_erase_ne ne,clean,lookup_mask _ clear]
    exact small_.fixed.outside _ _ ((a.outside _ _ away).trans (carry _ _ rd))
  have within : area⊆own.keys :=
    Finset.union_subset (fun i hi => start_.writable.table.live _ (List.mem_toFinset.mp hi))
      (apart.live.trans (Payload.kept (a.subset _ _)))
  refine ⟨pass,?_,?_,?_,within⟩
  · intro i row rd
    apply pass
    rw [lookup_mask _ (fun hit => dis i (within hit) (Finmap.mem_of_lookup_eq_some rd)),eq]
    exact First.recover dis _ _ rd
  · intro i row rd
    have read := apart.source_ i row rd
    rw [masked,mask_lookup] at read
    split at read
    · contradiction
    rename_i off_
    have old := a.subset _ _ _ _ read
    have away : i∉area := fun hit => (Finset.mem_union.mp hit).elim
      (fun bad => off (Finmap.mem_of_lookup_eq_some read) (List.mem_toFinset.mp bad)) off_
    rw [lookup_mask _ (dis _ (Finmap.mem_of_lookup_eq_some old))]
    apply pass
    rw [lookup_mask _ away,eq];exact First.retain _ _ _ _ old
  · obtain ⟨j,ord,nav,_,_,_,_,one_⟩ := small_.made
    have dec : order c x 1 z=order c x (height+1) nodeX := by
      rw [order_aim c x 1,order_aim c x (height+1),start_.returned.focus];rfl
    refine ⟨l,ord.length,nav.length,?_,one_.made.ordinary,one_.made.history,?_⟩
    · rw [dec];exact one_.outcome
    · have sz := one_.made.size
      have released := ready.count
      rw [count] at released
      have prior_ := start_.size
      change dst.size+(layout_ (bottom c x height nodeX).1).ordinary.length+
        (layout_ (bottom c x height nodeX).1).history.length≤before.size+12+ord.length+nav.length
      omega

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
