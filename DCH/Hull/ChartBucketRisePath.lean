module

public import DCH.Hull.ChartBucketRiseTreeMove
public import DCH.Hull.ChartBucketCarryLayout
import Mathlib.Tactic

/-! Relate each header on the actual descent stack to its parent
layout and split-repair shelf. The proof uses one shared heap so
that immutable endpoint rows need not be duplicated at each level. -/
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

variable {ids : Finset ℕ} {layout_ : ℕ→Layout}


inductive Path (c : Config) (m : Fleet) (h source : Rows 6) (epoch : Epoch) (fb : Row)
    (ids : Finset ℕ) (layouts : ℕ→Layout) (x : Leaf) :
    (n : ℕ) → Tier (n+1) → ℕ → List Record → (height : ℕ) → Tier (height+1) → Prop
  | root {n : ℕ} {z : Tier (n+1)} : Path c m h source epoch fb ids layouts x n z epoch.tree.fresh [] n z
  | up {n : ℕ} {parent : Tier (n+2)} {j : ℕ} {fs : List Record} {height : ℕ} {t : Tier (height+1)}
      (data : Data c m h source fb epoch.tree.fresh n parent (layouts parent.1))
      (earlier : parent.1<epoch.tree.fresh)
      (different : (Carry.child c x (n+1) parent).1≠parent.1)
      (shelf : ∀page,Agree c epoch.tree.fresh page → ∃left at_ right,
        Shelf c fb h (c.page parent.1) (layouts (Carry.child c x (n+1) parent).1).descriptor
          parent.2.arity (namedFocus c page x (n+1) parent) (layouts parent.1) left at_ right)
      (rest : Path c m h source epoch fb ids layouts x (n+1) parent j fs height t) :
      Path c m h source epoch fb ids layouts x n (Carry.child c x (n+1) parent) parent.1
        (Carry.frame c x (n+1) parent::fs) height t

theorem different (data : Data c m h source fb epoch.tree.fresh height parent T) (x : Leaf) :
    (Carry.child c x (height+1) parent).1≠parent.1 := by
  obtain ⟨_,_,_,_,_,entry_,_⟩ := locate data x (fun _ _ => rfl)
  obtain ⟨_,_,rd,_⟩ := entry_.2.1.2.indexed _ List.mem_cons_self
  obtain ⟨_,hit,_⟩ := LeafPage.Numeric.physical rd
  have live := Finmap.mem_of_lookup_eq_some (mask_keep _ _ _ _ hit)
  have away := off live
  change c.page (Carry.child c x (height+1) parent).1∉T.mask (c.page parent.1) at away
  intro eq
  rw [eq] at away
  exact away List.mem_cons_self

theorem follow {r : ℕ} {z : Tier (r+1)} {fs : List Record}
    (layers : Layer c m h source epoch fb ids layout_ r z)
    (finite : ∀i,c.active i → i<epoch.tree.fresh)
    (earlier : Path c m h source epoch fb ids layout_ x r z j fs height nodeX) :
    let found := bottom c x r z
    let frames := (HierarchySeekMachine.descent (Key.named c.tag x) (r+1) (tree c (r+1) z) fs).2
    ∃next rest,frames=Up.call c x found::rest ∧ Layer c m h source epoch fb ids layout_ 0 found ∧
      Path c m h source epoch fb ids layout_ x 0 found next rest height nodeX := by
  induction r generalizing j fs with
  | zero => exact ⟨j,fs,Up.step c x 0 z fs,layers,earlier⟩
  | succ n ih =>
    rw [Layer] at layers
    have data := layers.2.2.1
    have sub : Layer c m h source epoch fb ids layout_ n (Carry.child c x (n+1) z) :=
      (retrace (Sentinels.Symbolic.powers c.tag) x layers.2.2.2 []).1
    have step_ := Up.step c x (n+1) z fs
    dsimp only
    rw [step_]
    exact ih sub (.up data (finite _ data.active) (different data x)
      (fun _ agree => shelf data _ agree (descriptor sub.stored.physical)) earlier)

theorem path (state : Hierarchy c m h source epoch fb height nodeX ids layout_) (x : Leaf) :
    let found := bottom c x height nodeX
    ∃next rest,frames c x (height+1) nodeX=Up.call c x found::rest ∧
      Checked c epoch found ∧ Writable c m h source fb found (layout_ found.1) ∧
      Path c m h source epoch fb ids layout_ x 0 found next rest height nodeX := by
  obtain ⟨next,rest,stack,old,pass⟩ := follow (x:=x) state.layers state.limit .root
  rw [Layer] at old
  exact ⟨next,rest,stack,old.2.1,old.2.2,pass⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
