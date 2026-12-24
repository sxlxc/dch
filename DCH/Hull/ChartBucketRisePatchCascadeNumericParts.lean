module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericDispatch
import Mathlib.Tactic

/-! The two new writable masks do not overlap and they both preserve the original external rows. -/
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
  {cell : Cell} {depth : ℕ} {sl sr : Entries} {other_ desc hdr : ℕ} {ol nl or_ nr : List ℕ}
open Numeric (Duplex)

variable (prep : Prepared c fb u p a slot A marker_ st site_ low high d de ls cell rs)
    (made : DividedParent c fb u v p a slot A st site_ low high d de ls cell rs sl sr j other_ desc hdr ol nl or_ nr)

include prep
theorem fresh_cells (fresh : j∉u.heap.keys) :
    (cells (newCells ls cell rs d de j)).Nodup ∧
      ∀i∈(a.kept p u.heap).keys,i∉cells (newCells ls cell rs d de j) := by
  have prior := prep.physical.spine
  rw [prep.children] at prior
  have clean : j∉cells (ls++cell::rs) := by
    intro mem
    obtain ⟨b,hit,rfl⟩ := List.mem_map.mp mem
    exact fresh (prior.chain.live hit)
  constructor
  · have nd := prior.unique
    simp only [NavigationOverflow.newCells,cells,List.map_append,List.map_cons,
      List.nodup_append,List.nodup_cons,List.mem_append,List.mem_cons,not_or] at nd clean ⊢
    refine ⟨nd.1,⟨⟨Ne.symm clean.2.1,nd.2.1.1⟩,
      clean.2.2,nd.2.1.2⟩,?_⟩
    intro i hi t ht
    rcases ht with rfl|ht
    · exact nd.2.2 i hi _ (Or.inl rfl)
    rcases ht with rfl|ht
    · exact fun eq => clean.1 (eq ▸ hi)
    · exact nd.2.2 i hi _ (Or.inr ht)
  · intro i hi
    have ne : i≠j := fun eq => fresh (eq ▸ Payload.kept (a.subset _ _) hi)
    have away : i∉cells a.children := fun h => off hi (mask_iff.mpr (Or.inr h))
    rw [prep.children] at away
    simp only [NavigationOverflow.newCells,cells,List.map_append,List.map_cons,
      List.mem_append,List.mem_cons,not_or] at away ⊢
    exact ⟨away.1,away.2.1,ne,away.2.2⟩

include made
theorem DividedParent.parts :
    let left := rebuilt a a.descriptor a.header ol nl ((newCells ls cell rs d de j).take (degree c.exponent))
    let right := rebuilt a desc hdr or_ nr ((newCells ls cell rs d de j).drop (degree c.exponent))
    (∀i∈left.mask p,i∉right.mask other_) ∧
      Preserves (a.kept p u.heap) (left.kept p v.heap) ∧
      Preserves (a.kept p u.heap) (right.kept other_ v.heap) := by
  let L := rebuilt a a.descriptor a.header ol nl ((newCells ls cell rs d de j).take (degree c.exponent))
  let R := rebuilt a desc hdr or_ nr ((newCells ls cell rs d de j).drop (degree c.exponent))
  have old := fresh_cells prep made.fresh
  have away (i) (mem : i∈(spare (spare v.heap other_ desc hdr or_ nr) p a.descriptor a.header ol nl).keys) :
      i∉pages L p ∧ i∉pages R other_ := by
    rw [spare_keys,spare_keys] at mem
    exact ⟨fun h => (Finset.mem_sdiff.mp mem).2 (List.mem_toFinset.mpr h),
      fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp mem).1).2 (List.mem_toFinset.mpr h)⟩
  have lhs (i) (hi : i∈cells L.children) : i∈cells (newCells ls cell rs d de j) := by
    obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hi
    exact List.mem_map_of_mem (List.mem_of_mem_take mem)
  have rhs (i) (hi : i∈cells R.children) : i∈cells (newCells ls cell rs d de j) := by
    obtain ⟨c,mem,rfl⟩ := List.mem_map.mp hi
    exact List.mem_map_of_mem (List.mem_of_mem_drop mem)
  refine ⟨?_,?_,?_⟩
  · intro i hi hj
    rcases mask_iff.mp hi with pg|cl <;> rcases mask_iff.mp hj with pg'|cl'
    · have mem := live made.twins.outside i pg
      rw [spare_keys] at mem
      exact (Finset.mem_sdiff.mp mem).2 (List.mem_toFinset.mpr pg')
    · exact (away _ (made.exterior _ (rhs _ cl'))).1 pg
    · exact (away _ (made.exterior _ (lhs _ cl))).2 pg'
    · exact pieces old.1 _ i cl cl'
  · intro i row rd
    have mem := Finmap.mem_of_lookup_eq_some rd
    have off : i∉L.mask p := fun hit => (mask_iff.mp hit).elim
      (away _ (Payload.kept made.twins.keep mem)).1 (fun hi => old.2 _ mem (lhs _ hi))
    exact (L.outside _ _ off).trans (made.kept _ _ rd)
  · intro i row rd
    have mem := Finmap.mem_of_lookup_eq_some rd
    have off : i∉R.mask other_ := fun hit => (mask_iff.mp hit).elim
      (away _ (Payload.kept made.twins.keep mem)).2 (fun hi => old.2 _ mem (rhs _ hi))
    exact (R.outside _ _ off).trans (made.kept _ _ rd)


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
