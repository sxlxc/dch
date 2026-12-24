module

public import DCH.Hull.ChartBucketRisePatchHopRun
import Mathlib.Tactic

/-! Isolate precisely the temporary chart search stack. A completed return may rewrite its binary zipper, and therefore drops only those scratch writes from its resident effect. -/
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

def clean (h : Rows 6) (trash : List ℕ) := mask h trash.toFinset
def view (h : Rows 6) (trash : List ℕ) := Arena.project (F:=4) (clean h trash)


theorem view_keys (h : Rows 6) (trash : List ℕ) : (view h trash).keys=h.keys\trash.toFinset := by
  rw [view,clean,Arena.project_keys,mask_keys]

theorem view_kept (h : Rows 6) (trash : List ℕ) : Kept (view h trash) (Arena.project h) :=
  NavigationSpliceRepack.projected (mask_keep h trash.toFinset)

theorem view_same (live : i∈(view h trash).keys) :
    (Arena.project (F:=4) h).lookup i=(view h trash).lookup i := by
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp live
  exact ((view_kept _ _) _ _ rd).trans rd.symm

theorem scratch_off (scratch : R₀⊆trash.toFinset) (live : A⊆(view h trash).keys) :
    Disjoint R₀ A := by
  rw [view_keys] at live
  exact Finset.disjoint_left.mpr fun i hit mem => (Finset.mem_sdiff.mp (live mem)).2 (scratch hit)

theorem changed_clean (change_ : Mutation h k ((R₀∪A)∪A')) (scratch : R₀⊆trash.toFinset) :
    Mutation (clean h trash) (clean k trash) (A∪A') := by
  have drop := change_.trim trash.toFinset.toList
  refine ⟨drop.shape,drop.metadata,?_⟩
  intro i hi
  by_cases hidden : i∈trash.toFinset
  · simp only [clean,mask_lookup,hidden,ite_true]
  · apply drop.outside
    simp only [Finset.mem_union,not_or] at hi ⊢
    exact ⟨⟨fun hit => hidden (scratch hit),hi.1⟩,hi.2⟩

theorem fresh_active {l' : Page ℕ}
    (active : Patch.Active id slots fb c.tag base (Arena.project k) l' pin_ f_ A)
    (origin : Kept base (view h trash))
    (change_ : Mutation h k ((R₀∪A)∪f_.mutable))
    (live : f_.region∪A ⊆ (view h trash).keys) :
    Patch.Active id slots fb c.tag base (view k trash) l' pin_ f_ A := by
  have eq : (view k trash).keys=(view h trash).keys := by rw [view_keys,view_keys,change_.shape]
  apply active.move
  · intro i hit
    exact (view_same (eq ▸ live hit)).symm
  · intro i row rd
    rw [←view_same (eq ▸ Finmap.mem_of_lookup_eq_some (origin _ _ rd))]
    exact active.kept _ _ rd

theorem Suspended.pop (pending : Suspended c u trash (frame_::stack)) :
    ∃j cursor tail R₀,u.reg 56=.ptr j ∧
      (Arena.project u.heap).lookup j=some (frameRow (Locate.addr c (frame_.height+1) frame_.tree)
        frame_.tree.2.arity cursor tail) ∧
      Patch.Raw (Arena.project u.heap) cursor frame_.focus.path R₀ ∧ R₀⊆trash.toFinset ∧
      ∀{v : Split.Log.Mem} {f_ : Shell} {A : Finset ℕ},Carried u v f_ tail →
        Mutation u.heap v.heap ((R₀∪A)∪f_.mutable) → f_.region∪A ⊆ (view u.heap trash).keys →
        Suspended c v trash stack := by
  have data := pending.raw
  generalize eq : u.reg 56=ptr at data
  cases data with
  | @cons _ j _ _ cursor tail R₀ _ rd raw off rest =>
    refine ⟨j,_,_,_,rfl,rd,raw,?_,?_⟩
    · intro i hi
      have alive := PageSeekMachine.raw_live raw hi
      rw [Arena.project_keys] at alive
      by_contra bad
      exact Finset.disjoint_left.mp off hi (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨alive,bad⟩))
    · intro v f_ A returned change_ live
      refine ⟨?_,change_.managed pending.cleanup,(returned.saved 60 (by decide)).trans pending.head,
        (returned.saved 61 (by decide)).trans pending.zero⟩
      rw [returned.next,change_.shape]
      apply rest.shift (fun _ _ hi => Finset.mem_insert_of_mem (Finset.mem_union_right _ hi))
      intro i _ absent
      rw [view_keys] at live
      have no : i∉f_.region∪A := fun hit => absent
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (live hit)))
      have avoid : i∉R₀ := fun hit => absent (Finset.mem_insert_of_mem (Finset.mem_union_left _ hit))
      have fresh : i∉((R₀∪A)∪f_.mutable) := by
        simp only [Finset.mem_union,Patch.Shell.region,not_or] at no ⊢
        exact ⟨⟨avoid,no.2⟩,no.1.1⟩
      simp only [Arena.project_lookup,change_.outside i fresh]

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
