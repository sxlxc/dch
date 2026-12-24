module

public import DCH.Hull.ChartBucketRisePatchStock
import Mathlib.Tactic

/-! Recover the stronger ascent plan from the same live hierarchy and top-down search. -/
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

theorem Usable.stock {allowed : Finset ℕ}
    (old : Usable c m own source fb layout_ n₀ origin allowed above)
    (layer : Layer c m own source epoch fb ids layout_ n₀ origin)
    (joint : Joint c.registry c.extra c.pages c.page c.point own epoch.db.links m)
    (empty : Disjoint own.keys barrier)
    (clean_ : Disjoint above (images c m))
    (path : ∀W⊆allowed,∃final_,Stock c m fb own layout_ x epoch.tree.fresh barrier n₀ origin j
      W above stack height nodeX final_) :
    let z := bottom c x n₀ origin
    ∃remaining,Separate c own source fb z (layout_ z.1) remaining ∧
      ∃j stack final_,Stock c m fb own layout_ x epoch.tree.fresh barrier 0 z j (bottomRange c layout_ z)
        remaining stack height nodeX final_ := by
  induction n₀ generalizing j stack allowed above with
  | zero =>
    rw [Usable] at old
    exact ⟨above,old.1,j,stack,path _ old.2⟩
  | succ n ih =>
    rw [Usable] at old
    rw [Layer] at layer
    obtain ⟨room,mk,ptr,away,access⟩ := old
    obtain ⟨slice,clear,secondary,cap,other,next⟩ := access x
    have child : Layer c m own source epoch fb ids layout_ n (Carry.child c x (n+1) origin) :=
      (retrace (Sentinels.Symbolic.powers c.tag) x layer.2.2.2 []).1
    rw [bottom]
    have separate := envelope_excludes layer.2.2.1.stored ptr joint (joint.allocated _ layer.2.2.1.active) empty
    apply ih (j:=origin.1) (stack:=Carry.frame c x (n+1) origin::stack) next child
      (Finset.disjoint_union_left.mpr ⟨separate.mono_right Finset.subset_union_left,clean_⟩)
    intro W lower
    obtain ⟨_,_,_,_,panel,fit_⟩ := room.backed layer.2.2.1 ptr clear away secondary lower other joint empty clean_
    obtain ⟨final_,rest⟩ := path _ (fit_.trans cap)
    exact ⟨final_,.up panel rest⟩


def surround (before : Seek.Full) (frame : Rows 6) := Insert.insert (fresh before.heap) frame.keys

theorem surround_free (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame) :
    Disjoint own.keys (surround before frame) := by
  have sub : own.keys⊆before.heap.keys := Payload.kept (by rw [eq];exact First.retain _ _)
  exact Finset.disjoint_insert_right.mpr ⟨fun hit => fresh_free _ (sub hit),Finset.disjoint_left.mpr (fun i hi => dis i hi)⟩

structure Plan (c : Config) (m : Fleet) (own source : Rows 6) (epoch : Epoch)
    (fb : Row) (height : ℕ) (t : Tier (height+1)) (ids : Finset ℕ) (layout_ : ℕ→Layout)
    (x : Leaf) (remaining barrier : Finset ℕ) : Prop where
  agenda : Agenda c m own source epoch fb height t ids layout_ x remaining
  parents : let z := bottom c x height t
    ∀j stack,Path c m own source epoch fb ids layout_ x 0 z j stack height t →
      ∃final_,Stock c m fb own layout_ x epoch.tree.fresh barrier 0 z j (bottomRange c layout_ z)
        remaining stack height t final_

theorem Accessible.plan
    (old : Accessible c m own source epoch fb height nodeX ids layout_)
    (archive : Archive c own m epoch (frozen c m own) fb)
    (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame) (x : Leaf) :
    ∃remaining,Plan c m own source epoch fb height nodeX ids layout_ x remaining (surround before frame) := by
  obtain ⟨_,access⟩ := old.passive
  obtain ⟨remaining,apart,j,fs,final_,stock⟩ := access.stock (x:=x) (j:=epoch.tree.fresh) (stack:=[])
    old.ready.layers archive.index.joint (surround_free eq dis) (by simp) (fun W _ => ⟨W,.root⟩)
  refine ⟨remaining,agenda_of_levels apart stock.levels,?_⟩
  intro z j' fs' path
  obtain ⟨p₁,fr₁⟩ := Path.trace path
  obtain ⟨p₂,fr₂⟩ := Levels.trace (epoch:=epoch) stock.levels
  rw [pathFrames_zero] at fr₁ fr₂
  obtain rfl := (List.cons.inj (fr₁.trans fr₂.symm)).2
  rw [p₁,←p₂]
  exact ⟨final_,stock⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
