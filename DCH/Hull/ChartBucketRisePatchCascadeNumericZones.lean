module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericStorage
public import DCH.Hull.ChartBucketRisePatchTrioMark
import Mathlib.Tactic

/-! Overflow splits the parent into two disjoint writable envelopes. -/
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

include prep made
theorem DividedParent.markers :
    let L := rebuilt a a.descriptor a.header ol nl ((newCells ls cell rs d de j).take (degree c.exponent))
    let R := rebuilt a desc hdr or_ nr ((newCells ls cell rs d de j).drop (degree c.exponent))
    ∃ml mr,marker u.heap a.descriptor=some (.ptr ml) ∧
      marker v.heap a.descriptor=some (.ptr ml) ∧
      marker v.heap desc=some (.ptr mr) ∧
      mr∉(a.kept p u.heap).keys ∧
      Disjoint (envelope L p ml) (envelope R other_ mr) := by
  let L := rebuilt a a.descriptor a.header ol nl ((newCells ls cell rs d de j).take (degree c.exponent))
  let R := rebuilt a desc hdr or_ nr ((newCells ls cell rs d de j).drop (degree c.exponent))
  obtain ⟨ml,low,live⟩ := marking prep.physical.contents
  obtain ⟨_,phys⟩ := made.contains prep
  obtain ⟨mr,high,_⟩ := marking phys
  obtain ⟨new_,free⟩ := made.twins.fresh mr high
  obtain ⟨apart,_,right_⟩ := made.parts prep
  refine ⟨ml,mr,low,made.mark.trans low,high,new_,Finset.disjoint_left.mpr ?_⟩
  intro i hi hit
  rcases Finset.mem_insert.mp hi with eq|seen
  · subst i
    rcases Finset.mem_insert.mp hit with eq|hit
    · exact new_ (eq ▸ live)
    exact off (Payload.kept right_ live) (List.mem_toFinset.mp hit)
  have mem : i∈L.mask p := List.mem_toFinset.mp seen
  rcases Finset.mem_insert.mp hit with eq|hit
  · subst i
    exact (mask_iff.mp mem).elim free (marker_off_cells phys high made.split_.leftChildren.chain)
  exact apart _ mem (List.mem_toFinset.mp hit)

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
