module

public import DCH.Hull.ChartBucketRisePatchCascadePublishForked
import Mathlib.Tactic

/-! Read slot identities from the physical header pointers before admission. The allocation proof no longer has to assume the slot metadata. -/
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


namespace Publish
open Sentinels.Symbolic (nodes powers self writeRoots publish)
open SymbolicPath (cache_map contexts well_map cluster cluster_middle)
variable {n : ℕ} {t : Tier n} {v₀ : Tier (n+1)}
  {G H : Tier n → Prop} {g₀ g₁ : ℕ→Sentinels.Symbolic.Site}
  {gr : Carry.Results n} {rows : List ℕ}
  {shelf : Sentinels.Symbolic.Store (Tier n)}

variable {batch : Sentinels.Symbolic.Batch n} {wr : List Sentinels.Symbolic.Site}
    {fresh_ addr : ℕ} {valid : List ℕ}

variable {hasRoot : Bool} {requested : List ℕ} {marks : ℕ→ℕ}

theorem incoming
    (admit : Admissions epoch page post b h requested P b' k)
    (mem : i∈requested)
    (ptr : Held (Arena.project h) (page i) 1 (.ptr hd)) :
    b' (page i)=Enrol.start hd := by
  induction admit with
  | nil => simp at mem
  | @add c mid post m n b h q k j head rest blank step tail ih =>
    rcases List.mem_cons.mp mem with eq|mem
    · subst i
      obtain ⟨_,rd,val,_⟩ := blank.vacant.page.ports
      have read : Held (Arena.project h) (page j) 1 (.ptr head) := ⟨_,LeafPage.data rd,val⟩
      have same := Word.ptr.inj (Carry.field_unique ptr read)
      rw [same]
      exact (fresh_slot step tail).2
    exact ih mem (ptr.mono step.project)

theorem incoming_slot {B : Finset ℕ}
    (admit : Admissions epoch page post b h requested P b' k)
    (mem : i∈requested) (addr : page i=p)
    (slot_ : Storage q p (Enrol.start hd) R)
    (off : p∉B)
    (later : Kept (Arena.project (mask q B)) (Arena.project h)) :
    P.active i ∧ P.page i=p ∧ b' p=Enrol.start hd := by
  obtain ⟨v,rd,ptr,_⟩ := (Flat.base slot_.contents slot_.header).ports
  have read : Held (Arena.project (mask q B)) p 1 (.ptr hd) :=
    ⟨_,LeafPage.data ((lookup_mask _ off).trans rd),ptr⟩
  refine ⟨(admit.active _).mpr (Or.inl mem),(admit.address _ mem).trans addr,?_⟩
  rw [←addr] at read ⊢
  exact incoming admit mem (read.mono later)

theorem opening
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (add : Admissions epoch page post b h requested P b' k)
    (joint : Joint P.registry P.extra P.pages P.page P.point after db.links b') :
    Hold post P b b' u.heap (mask mid.heap own.keys) source := by
  have old := start_.stage
  have support : source.keys⊆u.heap.keys :=
    Payload.kept (fun _ _ rd => (layout_ (bottom c x height nodeX).1).subset
      (c.page (bottom c x height nodeX).1) u.heap _ _ (old.payload _ _ rd))
  refine ⟨joint.allocated,add.images_,fun _ hit => old.old.index.joint.live (images_inside _ _ hit),
    ?_,support⟩
  obtain ⟨_,entry⟩ := start_.enrolled
  rw [start_.returned.heap]
  exact Payload.kept (fun _ _ rd => entry.before _ _ (mask_keep _ _ _ _ rd))

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
