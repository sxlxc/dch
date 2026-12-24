module

public import DCH.Hull.ChartBucketRisePatchFitTable
import Mathlib.Tactic

/-! Each in-place ancestor publication re-establishes the cached extents of its entire subtree. -/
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

open Sentinels.Symbolic (nodes powers)
variable {α : Type} {g₀ g₁ : ℕ → Sentinels.Symbolic.Site} {tX : Tier n} {yT : Tier (height+1)}
    {ok_ pred_ : Tier n → Prop} {qX : Sentinels.Symbolic.Page (Tier n)}
namespace SymbolicPath

theorem Updated.upper
    (step : Updated c epoch x height (Carry.child c x (height+1) parent) yT)
    (cached : Cached epoch.tree.extents (height+2) parent)
    (unique_ : (nodes (height+2) parent).Nodup)
    (fresh_ : epoch.tree.fresh+1∉nodes (height+2) parent) :
    Updated c epoch x (height+1) parent (updatedParent c x height parent yT) := by
  rw [Cached] at cached
  obtain ⟨siblings,prev,next,others⟩ := contexts_nodes c x (parent:=parent) cached.2 yT
  let z := Carry.child c x (height+1) parent
  let up := updatedParent c x height parent yT
  have new_ : (nodes (height+2) up).Perm ((epoch.tree.fresh+1)::nodes (height+2) parent) :=
    next.trans ((List.Perm.cons _ (step.names.append_right siblings)).trans
      ((List.Perm.swap ..).trans (List.Perm.cons _ prev.symm)))
  have unused : ((epoch.tree.fresh+1)::nodes (height+2) parent).Nodup :=
    List.nodup_cons.mpr ⟨fresh_,unique_⟩
  obtain ⟨off,_⟩ := List.nodup_cons.mp (next.nodup_iff.mp (new_.nodup_iff.mpr unused))
  have separate : List.Disjoint (nodes (height+1) z) siblings :=
    (List.nodup_cons.mp (prev.nodup_iff.mp unique_)).2.disjoint
  have write : ∀j,writesAt c epoch x j (height+1) parent=
      Function.update (writesAt c epoch x parent.1 height z)
        parent.1 (Sentinels.Symbolic.self (height+2) up) := parent_writes step.single.upper
  refine ⟨step.single.upper,new_,?_,?_⟩
  · intro j
    rw [write,Cached]
    refine ⟨Function.update_self ..,?_⟩
    let either := fun y => Cached epoch.tree.extents (height+1) y ∨ y=yT
    have valid : Well (height+1) either up.2.dir :=
      (cached.2.weaken (cond:=either) (fun _ h => .inl h)).closed (powers c.tag) x []
        (fun _ v => v) (.tip (.inr rfl))
    apply well_map valid
    intro y hy mem
    rcases others _ mem with same|⟨_,side_⟩
    · have equal : y=yT := congrArg (fun e => e.data) same
      subst y
      exact cache_map (step.valid parent.1) fun i hi =>
        Function.update_of_ne (fun eq : i=parent.1 => off (eq ▸ List.mem_append_left _ hi)) ..
    · have present : ∀i∈nodes (height+1) y,i∈siblings := side_
      have old_ : Cached epoch.tree.extents (height+1) y := by
        rcases hy with prior_|rfl
        · exact prior_
        · have root_ : z.1∈nodes (height+1) z := List.mem_cons_self
          exact False.elim (separate root_ (present _ (step.names.mem_iff.mpr (List.mem_cons_of_mem _ root_))))
      apply cache_map old_
      intro i hi
      have away : i≠parent.1 := fun eq => off (eq ▸ List.mem_append_right _ (present _ hi))
      have safe : i≠epoch.tree.fresh+1 := fun eq =>
        fresh_ (eq ▸ prev.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ (present _ hi))))
      rw [Function.update_of_ne away]
      exact step.fixed _ i (fun hit => separate hit (present _ hi)) safe
  · intro j i hi safe
    have away : i≠parent.1 := fun eq => hi (eq ▸ List.mem_cons_self)
    rw [write,Function.update_of_ne away]
    exact step.fixed _ i (fun hit =>
      hi (prev.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ hit)))) safe

end SymbolicPath

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
