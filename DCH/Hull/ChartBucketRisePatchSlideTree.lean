module

public import DCH.Hull.ChartBucketRisePatchSlideSeparate
import Mathlib.Tactic

/-! An arbitrary height index remains editable after a physical secondary transaction, including a nonempty new secondary image. -/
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

open Patch (Pin Foot Ports Shell Meet)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept Ref)
open Carry (key)
variable {α : Type} {addr labels labels' : α→ℕ} {tag : Point→ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α} {entry_ : Item α}
    {t_ : Rows 6} {f_ : Shell} {pin : Ports} {cell : Cell} {A' B remaining above : Finset ℕ}
    {base : Rows 4} {layout_ : ℕ→Layout} {ids : Finset ℕ}


theorem lower_shrink
    (old : lowerSafe c fb h x height parent remaining) (sub : A⊆remaining) :
    lowerSafe c fb h x height parent A := by
  intro e hit
  exact Carry.to_slot ((old e hit).mono (Patch.loosen _ sub))

theorem lower_cut
    (fits : remaining⊆A) (free : Disjoint remaining B) :
    remaining⊆A\B :=
  fun _ hi => Finset.mem_sdiff.mpr ⟨fits hi,Finset.disjoint_left.mp free hi⟩

theorem Usable.renew {allowed : Finset ℕ}
    (usable : Usable c m h source fb layout_ height nodeX allowed above)
    (layers : Layer c m h source epoch fb ids layout_ height nodeX)
    (archive : Archive c h m epoch (frozen c m h) fb)
    (pub : Public c h) (payload : Preserves source (frozen c m h))
    (step : (atExtra c e').step h k m b out.db)
    (live : above⊆k.keys) :
    Usable (atExtra c e') b k source fb layout_ height nodeX (allowed\images c b) above := by
  induction height generalizing allowed above with
  | zero =>
    rw [Usable] at usable ⊢
    rw [Layer] at layers
    have tab := layers.2.2
    have member := archive.index.joint.allocated _ tab.active
    have moved := reserved archive pub step tab.reserved member
    have safe := disjoint_images moved step.joint member
    exact ⟨usable.1.renew (advance archive pub step tab.reserved member) payload live tab.align,
      lower_cut usable.2 safe⟩
  | succ n ih =>
    rw [Usable] at usable ⊢
    rw [Layer] at layers
    have data := layers.2.2.1
    have member := archive.index.joint.allocated _ data.active
    have mv := advance archive pub step data.stored member
    have moved := reserved archive pub step data.stored member
    have safe := disjoint_images moved step.joint member
    obtain ⟨room,mk,mark,dis,provide⟩ := usable
    have current : marker k (layout_ nodeX.1).descriptor=some (.ptr mk) := by
      rw [marker,mv.descriptor];exact mark
    refine ⟨room_move (c:=c) mv data room,mk,current,dis,?_⟩
    intro x
    obtain ⟨slice,away,_,cap,other,next_⟩ := provide x
    have child : Layer c m h source epoch fb ids layout_ n (Carry.child c x (n+1) nodeX) :=
      (retrace (Sentinels.Symbolic.powers c.tag) x layers.2.2.2 []).1
    have seen := Finset.union_subset (envelope_live moved.physical current) live
    let small := slice\images c b
    have sub : small⊆slice := Finset.sdiff_subset
    refine ⟨small,away.mono_right sub,?_,?_,?_,ih next_ child seen⟩
    · intro i hi inside
      exact (Finset.mem_sdiff.mp inside).2 (Finset.mem_biUnion.mpr ⟨_,member,hi⟩)
    · refine lower_cut ((Finset.union_subset_union sub (Finset.Subset.refl _)).trans cap)
        (Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint,safe⟩)
    · exact lower_shrink (c:=c) (lower_move mv data other) (Finset.union_subset_union (Finset.Subset.refl _) sub)

theorem Accessible.renew
    (old : Accessible c m h source epoch fb height nodeX ids layout_)
    (archive : Archive c h m epoch (frozen c m h) fb)
    (payload : Preserves source (frozen c m h))
    (step : (atExtra c e').step h k m b out.db)
    (same : out.tree=epoch.tree) :
    Accessible (atExtra c e') b k source out fb height nodeX ids layout_ := by
  obtain ⟨_,access⟩ := old.passive
  exact ⟨old.ready.renew archive payload step same,_,
    access.renew old.ready.layers archive old.ready.public_ payload step (Finset.empty_subset _)⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
