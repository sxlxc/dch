module

public import DCH.Hull.ChartBucketRisePatchCascadeExecute
import Mathlib.Tactic

/-! Keep a list of freshly allocated sibling pages awaiting registry admission. The mask removes both the new page and its empty secondary header before checking the rest. -/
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

structure Blank (c : Config) (m : Fleet) (h : Rows 6) (p hd : ℕ) : Prop where
  vacant : Vacant c m h p hd
  pointer : ∀row,h.lookup p=some row → ∃j,row 0=.ptr j

theorem Blank.public_ (blank : Blank c m h p hd) : ∀row,h.lookup p=some row → ∀x,row 0≠.scalar x := by
  intro row hit x
  obtain ⟨_,ptr⟩ := blank.pointer _ hit
  simp [ptr]

theorem Blank.live (blank : Blank c m h p hd) : ({p,hd} : Finset ℕ)⊆h.keys := by
  obtain ⟨_,page_,_⟩ := blank.vacant.page.ports
  obtain ⟨_,header_,_⟩ := blank.vacant.page.header
  exact Finset.insert_subset_iff.mpr ⟨Finmap.mem_of_lookup_eq_some page_,
    Finset.singleton_subset_iff.mpr (Finmap.mem_of_lookup_eq_some header_)⟩

theorem Blank.relocate
    (blank : Blank c m h p hd) (keep : Preserves h k)
    (away : ∀i∈h.keys,i∉c.area m → i∉post.area b) :
    Blank post b k p hd := by
  have page_ : p∈h.keys := blank.live (by simp)
  have head_ : hd∈h.keys := blank.live (by simp)
  have same {i} (mem : i∈h.keys) : k.lookup i=h.lookup i := by
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp mem
    exact (keep _ _ rd).trans rd.symm
  refine ⟨⟨?_,away _ page_ blank.vacant.free,away _ head_ blank.vacant.blank⟩,?_⟩
  · apply ResidentFleet.slot_mono (v:=Enrol.start hd) blank.vacant.page
    rw [Enrol.start_region]
    exact fun _ hit => same (blank.live hit)
  · rw [same page_]
    exact blank.pointer

inductive Vacancies (c : Config) (m : Fleet) : Rows 6 → (ℕ→ℕ) → List ℕ → Prop
  | nil {h : Rows 6} {page : ℕ→ℕ} : Vacancies c m h page []
  | add {h : Rows 6} {page : ℕ→ℕ} {i hd : ℕ} {rest : List ℕ}
    (blank : Blank c m h (page i) hd)
    (tail : Vacancies c m (mask h {page i,hd}) page rest) :
    Vacancies c m h page (i::rest)

theorem Vacancies.relocate
    (old : Vacancies c m h page requested)
    (keep : Preserves h k)
    (away : ∀i∈h.keys,i∉c.area m → i∉post.area b)
    (same : ∀i∈requested,new_ i=page i) :
    Vacancies post b k new_ requested := by
  induction old generalizing k with
  | nil => exact .nil
  | @add h page i hd rest blank tail ih =>
    have eq := same i List.mem_cons_self
    apply Vacancies.add (hd:=hd)
    · rw [eq];exact blank.relocate keep away
    rw [eq]
    apply ih (masked_keep keep (Finset.Subset.refl _))
    · exact fun _ hit => away _ (Payload.kept (mask_keep _ _) hit)
    · exact fun _ hit => same _ (List.mem_cons_of_mem _ hit)

theorem Vacancies.move
    (old : Vacancies c m h page requested)
    (keep : Preserves h k) : Vacancies c m k page requested :=
  old.relocate keep (fun _ _ x => x) (fun _ _ => rfl)

theorem Vacancies.register
    (old : Vacancies c m (mask h {p,hd}) page requested)
    (step : NewPage c post m b h k epoch i p hd) :
    Vacancies post b k page requested := by
  obtain ⟨_,_,added⟩ := step.added
  have free (j) (hit : j∈(mask h {p,hd}).keys) :
      j∈h.keys ∧ j≠p ∧ j≠hd := by
    simpa [mask_keys] using hit
  refine old.relocate ?_ ?_ (fun _ _ => rfl)
  · intro j row rd
    obtain ⟨here,off,_⟩ := free j (Finmap.mem_of_lookup_eq_some rd)
    exact (step.same j here off).trans (mask_keep _ _ _ _ rd)
  · intro j hit off
    obtain ⟨here,ne,neq⟩ := free _ hit
    rw [step.config,step.fleet]
    exact added.free step.slot _ here ne neq off


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
