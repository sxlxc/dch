module

public import DCH.Hull.ChartBucketRisePatchTrio
import Mathlib.Tactic

/-! The page marker survives a split on the left. Its fresh counterpart on the right cannot alias any child-list cell. -/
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

variable {ids : Finset ℕ} {layout_ : ℕ→Layout} {marks : ℕ→ℕ}
    {left right : Parent} {mk ml mr : ℕ}

variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)

theorem marking (phys : Contains h a p slot) :
    ∃i,marker h a.descriptor=some (.ptr i) ∧ i∈(a.kept p h).keys := by
  obtain ⟨row,i,rd,ptr,_,entry⟩ := phys.tip.descriptor
  have read := (exposed (a:=a) (h:=h) rd).2.2
  rw [←NavigationSpliceRepack.projectedCore] at entry
  obtain ⟨v,found,_⟩ := LeafPage.Numeric.physical entry
  exact ⟨i,by rw [Shield.marker,read,Option.map_some,ptr],Finmap.mem_of_lookup_eq_some found⟩

theorem marker_off_cells (phys : Contains h a p slot)
    (hit : marker h a.descriptor=some (.ptr i))
    (chain : NavigationChildren.RowsAt h cs) : i∉cells cs := by
  obtain ⟨row,k,rd,ptr,_,entry⟩ := phys.tip.descriptor
  have read := (exposed (a:=a) (h:=h) rd).2.2
  rw [Shield.marker,read,Option.map_some] at hit
  obtain rfl := Word.ptr.inj (ptr.symm.trans (Option.some.inj hit))
  rw [←NavigationSpliceRepack.projectedCore] at entry
  obtain ⟨v,found,eq⟩ := LeafPage.Numeric.physical entry
  have zero : v 0=.nil := congrFun eq 0
  have seen := a.subset p h _ _ found
  induction cs with
  | nil => simp [cells]
  | cons x xs ih =>
    rw [NavigationChildren.RowsAt] at chain
    intro mem
    rcases List.mem_cons.mp mem with left|inside
    · rw [left] at seen
      obtain rfl := Option.some.inj (seen.symm.trans chain.1)
      contradiction
    exact ih chain.2 inside

include all_
theorem divided_zones :
    let L := ChildEdit.first a r epoch j (degree c.exponent) ord nav
    let R := second a r epoch j (degree c.exponent) d hd ord' nav'
    ∃ml mr,marker u.heap a.descriptor=some (.ptr ml) ∧
      marker v.heap a.descriptor=some (.ptr ml) ∧
      marker v.heap d=some (.ptr mr) ∧
      mr∉(a.kept (c.page z.1) u.heap).keys ∧
      Disjoint (envelope L (c.page z.1) ml) (envelope R p mr) := by
  let L := ChildEdit.first a r epoch j (degree c.exponent) ord nav
  let R := second a r epoch j (degree c.exponent) d hd ord' nav'
  have st := all_.st
  have made := all_.made
  obtain ⟨ml,low,live⟩ := marking st.contents
  obtain ⟨_,phys⟩ := contains st made
  obtain ⟨mr,high,_⟩ := marking phys
  obtain ⟨new_,free⟩ := made.twins.fresh mr high
  obtain ⟨apart,_,right_⟩ := parts st made
  refine ⟨ml,mr,low,made.mark.trans low,high,new_,Finset.disjoint_left.mpr ?_⟩
  intro i hi hit
  rcases Finset.mem_insert.mp hi with eq|seen
  · subst i
    rcases Finset.mem_insert.mp hit with eq|hit
    · exact new_ (eq ▸ live)
    exact off (Payload.kept right_ live) (List.mem_toFinset.mp hit)
  have mem : i∈L.mask (c.page z.1) := List.mem_toFinset.mp seen
  rcases Finset.mem_insert.mp hit with eq|hit
  · subst i
    exact (mask_iff.mp mem).elim free (marker_off_cells phys high made.split_.leftChildren.chain)
  exact apart _ mem (List.mem_toFinset.mp hit)

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
