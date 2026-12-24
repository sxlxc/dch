module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericEnrol
public import DCH.Hull.ChartBucketRisePatchCascadeRegisterSteps
import Mathlib.Tactic

/-! Carry the storage of all old and newly created pages through the admissions loop. -/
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


variable {requested : List ℕ}

theorem named_slot
    (admit : Admissions epoch page c m h requested P b k)
    (here : p∈c.pages) :
    p∈P.pages ∧ b p=m p := by
  induction admit with
  | nil => exact ⟨here,rfl⟩
  | @add c mid post m n b h q k i hd rest blank step later ih =>
    obtain ⟨mem,eq⟩ := ih (by rw [step.pages];exact Finset.mem_insert_of_mem here)
    refine ⟨mem,eq.trans ?_⟩
    rw [step.fleet,Enrol.extend,Function.update_of_ne (fun (ne : p=page i) => step.slot.new (ne ▸ here))]

theorem fresh_slot
    (step : NewPage c post m b h k epoch i p hd)
    (later : Admissions epoch page post b k requested P b' q) :
    p∈P.pages ∧ b' p=Enrol.start hd := by
  obtain ⟨mem,eq⟩ := named_slot later (p:=p) (by rw [step.pages];exact Finset.mem_insert_self ..)
  exact ⟨mem,eq.trans (by rw [step.fleet,Enrol.extend,Function.update_self])⟩

/-- Registration writes a back-pointer on the pages being admitted. The ownership
facts avoid a global heap-agreement premise across those writes. -/
theorem registered_storage
    (admit : Admissions epoch page c m h requested P b k)
    (member : p∈P.pages)
    (held : Storage h p (b p) a)
    (reserved : Private c m p a)
    (apart : ∀i∈requested,page i≠p →
        page i∉a.mask p ∧ (b (page i)).header∉a.mask p) :
    Storage k p (b p) a ∧ Private P b p a := by
  induction admit with
  | nil => exact ⟨held,reserved⟩
  | @add c mid post m n b h q k i hd rest blank step later ih =>
    obtain ⟨_,assigned⟩ := fresh_slot step later
    have old (j) (hit : j∈a.mask p) (ne : j≠p) (nh : j≠a.header) : j∉c.area m :=
      fun bad => reserved j bad ne nh hit
    have slots (j) (hit : j∈a.mask p) (ne : j≠p) (nh : j≠a.header) : j≠page i ∧ j≠hd := by
      by_cases eq : page i=p
      · rw [eq] at assigned ⊢
        have same := held.header
        rw [assigned] at same
        exact ⟨ne,by rw [←show a.header=hd from same];exact nh⟩
      obtain ⟨page_,hdr⟩ := apart i List.mem_cons_self eq
      rw [assigned] at hdr
      exact ⟨fun bad => page_ (bad ▸ hit),fun bad => hdr (bad ▸ hit)⟩
    refine ih member ?_ ?_ (fun j hit => apart j (List.mem_cons_of_mem _ hit))
    · by_cases eq : page i=p
      · subst p
        rw [assigned] at held ⊢
        exact storage_enrol held step
      have image : images post b=images c m := later.images_.trans step.images_eq
      apply storage_other held step (apart _ List.mem_cons_self eq).1
      intro hit
      have mem : page i∈images post b := Finset.mem_biUnion.mpr ⟨_,member,hit⟩
      rw [image] at mem
      exact step.slot.free (images_inside _ _ mem)
    · intro j mem ne nh hit
      obtain ⟨_,_,add⟩ := step.added
      obtain ⟨away,far⟩ := slots _ hit ne nh
      rw [step.config,step.fleet] at mem
      exact add.free step.slot _ (held.live j hit) away far (old _ hit ne nh) mem

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
