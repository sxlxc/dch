module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterClose
import Mathlib.Tactic

/-! Fresh secondary addresses and retained pointers across a run of admissions. -/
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

theorem Vacancies.register_mask
    (old : Vacancies c m (mask (mask h A) {p,hd}) page requested)
    (step : NewPage c post m b h k epoch i p hd) :
    Vacancies post b (mask k A) page requested := by
  obtain ⟨_,_,added⟩ := step.added
  have free (j) (hit : j∈(mask (mask h A) {p,hd}).keys) :
      (j∈h.keys ∧ j∉A) ∧ j≠p ∧ j≠hd := by
    simpa [mask_keys] using hit
  refine old.relocate ?_ ?_ (fun _ _ => rfl)
  · intro j row rd
    obtain ⟨⟨here,away⟩,off,_⟩ := free j (Finmap.mem_of_lookup_eq_some rd)
    rw [lookup_mask _ away,step.same j here off]
    exact mask_keep _ _ _ _ (mask_keep _ _ _ _ rd)
  · intro j hit off
    obtain ⟨⟨here,_⟩,ne,neq⟩ := free _ hit
    rw [step.config,step.fleet]
    exact added.free step.slot _ here ne neq off

theorem Admissions.keep
    (add : Admissions epoch page c m h requested post b k)
    (slots : Vacancies c m (mask h A) page requested)
    (clear : frame.keys⊆A)
    (live : Preserves frame (frozen c m h)) :
    Preserves frame (frozen post b k) := by
  induction add with
  | nil => exact live
  | @add c mid post m n b h q k i hd rest blank step tail ih =>
    cases slots with
    | @add _ _ _ a _ second later =>
      obtain ⟨s,first_,ptr,_⟩ := blank.vacant.page.ports
      obtain ⟨t,second_,addr,_⟩ := second.vacant.page.ports
      obtain rfl := Option.some.inj (first_.symm.trans (mask_keep _ _ _ _ second_))
      obtain rfl := Word.ptr.inj (ptr.symm.trans addr)
      have small := second.live
      rw [mask_keys] at small
      apply ih (later.register_mask step)
      apply step.keep live
      · exact fun hit => (Finset.mem_sdiff.mp (small (by simp))).2 (clear hit)
      · exact fun hit => (Finset.mem_sdiff.mp (small (by simp))).2 (clear hit)

theorem Admissions.link
    (add : Admissions epoch page c m h requested post b k)
    (hit : j∈requested ∨ LinkedHead c h j) :
    LinkedHead post k j := by
  induction add with
  | nil => exact hit.resolve_left (by simp)
  | @add c mid post m n b h q k i hd rest blank step tail ih =>
    apply ih
    rcases hit with mem|⟨active,row,rd,ptr⟩
    · rcases List.mem_cons.mp mem with rfl|later
      · refine Or.inr ⟨(step.growth.active _).mpr (Or.inl rfl),?_⟩
        rw [step.name,Function.update_self]
        exact step.back
      exact Or.inl later
    refine Or.inr ⟨(step.growth.active _).mpr (Or.inr active),row,?_,?_⟩
    · rw [step.growth.address _ active]
      exact (step.same _ (Finmap.mem_of_lookup_eq_some rd) (fun eq => step.slot.new
        (eq ▸ step.before.joint.allocated _ active))).trans rd
    · rw [step.growth.back _ active];exact ptr

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
