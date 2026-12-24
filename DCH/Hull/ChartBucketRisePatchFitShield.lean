module

public import DCH.Hull.ChartBucketRisePatchFitSeal
import Mathlib.Tactic

/-! Fence off every old internal page except the edited bottom. Replay the deterministic splice to obtain its full local footprint. -/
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

variable {r' : Splice} {B : Finset ℕ}

open Sentinels.Symbolic (nodes powers)
open SymbolicPath (Snapshot)
variable {tX : Tier n} {yT : Tier (height+1)}

variable {marks : ℕ→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store ℕ} {tag : Point→ℕ}
open NavigationSpliceRepack (hide)
open PageResidentMachine (item)

theorem OwnedTree.bottom_input
    (old : OwnedTree c m own source epoch fb ids layout_ marks height nodeX)
    (x : Leaf) :
    let z := bottom c x height nodeX
    z.1∈ids ∧ Writable c m (mask own (outsideZones c layout_ marks ids z.1)) source fb z (layout_ z.1) := by
  induction height with
  | zero =>
    have layer := old.layout
    rw [Layer] at layer
    exact ⟨layer.1,old.stores⟩
  | succ n ih =>
    have layer := old.layout
    rw [Layer] at layer
    exact ih (old.child ((focus_item c x layer.2.2.2 []).1))

theorem OwnedTree.whole
    (old : OwnedTree c m own source epoch fb ids layout_ marks height nodeX)
    (design : Zoning c m own source ids layout_ marks)
    (x : Leaf) :
    let z := bottom c x height nodeX
    let support := outsideZones c layout_ marks ids z.1
    Separate c own source fb z (layout_ z.1) support ∧ ancestors c layout_ marks x height nodeX ∅⊆support := by
  let z := bottom c x height nodeX
  let support := outsideZones c layout_ marks ids z.1
  obtain ⟨mem,tab⟩ := old.bottom_input x
  have small : support⊆zoneSet c layout_ marks ids := zoneSet_mono (Finset.erase_subset ..)
  have sep := design.others mem
  have free := Finset.disjoint_right.mp sep
  have keys := tab.table.keys
  have aligned := tab.table.alignment
  rw [kept_mask] at keys aligned
  have outside : ∀i∈support,i∈((layout_ z.1).kept (c.page z.1) own).keys := by
    intro i hi
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (design.live (small hi))
    exact Finmap.mem_of_lookup_eq_some (((layout_ z.1).outside _ _
      (fun bad => free hi (Finset.mem_insert_of_mem (List.mem_toFinset.mpr bad)))).trans rd)
  refine ⟨⟨outside,aligned,keys,?_⟩,?_⟩
  · intro i hi hit
    obtain rfl := Word.ptr.inj (Option.some.inj (hi.symm.trans (design.mark _ mem)))
    exact free hit (Finset.mem_insert_self ..)
  · have bound := old.budget x ∅
    rw [Finset.union_empty] at bound
    have dis : ∀i∈ancestors c layout_ marks x height nodeX ∅,i∉zone c layout_ marks z.1 := by
      have safe : OffBranch c ids layout_ marks ∅ height nodeX := ⟨Finset.empty_subset _,by simp⟩
      have along {n : ℕ} {t : Tier (n+1)}
          (tree_ : OwnedTree c m own source epoch fb ids layout_ marks n t)
          {a : Finset ℕ} (safe_ : OffBranch c ids layout_ marks a n t) :
          Disjoint (ancestors c layout_ marks x n t a)
            (zone c layout_ marks (bottom c x n t).1) := by
        induction n generalizing a with
        | zero =>
          have layer := tree_.layout
          rw [Layer] at layer
          exact safe_.entry layer.1
        | succ n ih =>
          have layer := tree_.layout
          rw [Layer] at layer
          have chosen := (focus_item c x layer.2.2.2 []).1
          exact ih (tree_.child chosen) (safe_.child design tree_.clean.unique chosen layer.1)
      exact fun _ hi => Finset.disjoint_left.mp (along old safe) hi
    intro i hi
    obtain ⟨j,hj,belongs⟩ := Finset.mem_biUnion.mp (branch_subset (bound (Finset.mem_union_right _ hi)))
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨fun eq => dis _ hi (eq ▸ belongs),hj⟩,belongs⟩

theorem Begun.fence {time cap : ℕ}
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (keys : Preserves source (frozen c m own))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (apart : let z := bottom c x height nodeX
      Separate c own source fb z (layout_ z.1) A)
    (edit : BottomEdit c post b own epoch fb height nodeX layout_ x mid r u v remaining l)
    (call : Up.fit.Runs u v time cap) :
    BottomEdit c post b own epoch fb height nodeX layout_ x mid r u v (A∪images c m) l := by
  obtain ⟨_,prep,guard_⟩ := start_.guarded eq old keys input (apart.protected start_.writable old keys)
  obtain ⟨_,_,_,top⟩ := start_.stack
  have paid := entries_le state.root_ start_.entered.lessOrGreater (order c x (height+1) nodeX)
  obtain ⟨_,_,other,small_⟩ := small_runs start_.stage prep guard_ top edit.room start_.checked.cached paid
  obtain rfl := PairPage.identical other call
  obtain ⟨_,_,_,_,_,_,_,new_⟩ := small_.made
  obtain ⟨_,_,_,_,_,_,_,prior_⟩ := edit.made
  obtain rfl := BTree.Growth.one.inj (new_.outcome.symm.trans prior_.outcome)
  exact small_

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
