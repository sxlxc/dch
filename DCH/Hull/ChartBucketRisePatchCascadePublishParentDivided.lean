module

public import DCH.Hull.ChartBucketRisePatchCascadePublishParentPacked
import Mathlib.Tactic

/-! Both higher-level pages produced by a parent split retain the physical data needed for the next insertion. -/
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

variable {st : Entries} {site_ : Carry.Focus} {low high : Element} {ls rs : List Cell}
  {cell : Cell} {depth : ℕ} {sl sr : Entries} {other_ desc hdr : ℕ} {ol nl or_ nr : List ℕ}
open Numeric (Duplex)

variable (prep : Prepared c fb u p a slot A marker_ st site_ low high d de ls cell rs)
    (live : A⊆u.heap.keys)

include prep live
theorem divided_pages
    (made : DividedParent c fb u v p a slot A st site_ low high d de ls cell rs sl sr j other_ desc hdr ol nl or_ nr)
    (positive : 0<degree c.exponent) (full : 2*degree c.exponent≤st.arity)
    (left : Duplex v.heap fb c.tag p
      (rebuilt a a.descriptor a.header ol nl ((newCells ls cell rs d de j).take (degree c.exponent))) sl)
    (right : Duplex v.heap fb c.tag other_
      (rebuilt a desc hdr or_ nr ((newCells ls cell rs d de j).drop (degree c.exponent))) sr)
    (pins : Numeric.Pointers (Arena.project v.heap) (newCells ls cell rs d de j) (sequence site_ low high)) :
    let L := rebuilt a a.descriptor a.header ol nl ((newCells ls cell rs d de j).take (degree c.exponent))
    let R := rebuilt a desc hdr or_ nr ((newCells ls cell rs d de j).drop (degree c.exponent))
    ParentPage c.tag fb (mask v.heap A) p L sl ∧ ParentPage c.tag fb (mask v.heap A) other_ R sr := by
  have eq := made.outcome
  rw [NavigationRepairFocus.overflow _ _ _ _ _ full] at eq
  obtain ⟨rfl,rfl⟩ := BTree.Growth.two.inj eq
  obtain ⟨ml,mr,old,lo,hi,fresh,_⟩ := made.markers prep
  have same := Word.ptr.inj (Option.some.inj (old.symm.trans prep.marked))
  subst ml
  have off : marker_∉A := Finset.disjoint_left.mp prep.free (Finset.mem_insert_self ..)
  have new_ : mr∉A := fun hit => fresh (live_mask prep.free live hit)
  obtain ⟨_,lk,rk⟩ := made.parts prep
  let xs := sequence site_ low high
  let g := degree c.exponent
  have leftLen : (xs.take g).length=g := by
    rw [List.length_take]
    have len : xs.length=st.arity+1 := prep.measure.1
    unfold g
    omega
  have rightLen : (xs.drop g).length=st.arity+1-g := by
    rw [List.length_drop];exact congrArg (fun n => n-g) prep.measure.1
  have leftNon : xs.take g≠[] := by
    intro empty;rw [empty,List.length_nil] at leftLen;unfold g at leftLen;omega
  have rightNon : xs.drop g≠[] := by
    intro empty;rw [empty,List.length_nil] at rightLen;unfold g at rightLen;omega
  have bounds := bounds_after prep made.kept
  constructor
  · refine parent_page (c:=c) left lo (outside_footprint prep lk off live)
      (List.forall₂_take g pins) ?_ leftLen made.ordinary made.history
      (fun _ hit => bounds _ (List.mem_of_mem_take hit))
    exact (NavigationCanonical.pack_items low (xs.take g) g).trans (ite_eq_right leftNon)
  · refine parent_page (c:=c) right hi (outside_footprint prep rk new_ live)
      (List.forall₂_drop g pins) ?_ rightLen made.ordinary' made.history'
      (fun _ hit => bounds _ (List.mem_of_mem_drop hit))
    exact (NavigationCanonical.pack_items high (xs.drop g) (st.arity+1-g)).trans (ite_eq_right rightNon)

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
