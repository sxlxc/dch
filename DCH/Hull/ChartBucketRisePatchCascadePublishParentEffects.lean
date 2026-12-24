module

public import DCH.Hull.ChartBucketRisePatchCascadePublishParentEdit
import Mathlib.Tactic

/-! Update the physical ledger and recover reusable parent pages for both arms of the repair instruction. -/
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

variable (ledger_ : Ledger post P b b' u.heap frame source ids layout_ marks)
    (supp : Hold post P b b' u.heap frame source)
    (occupied : post.area b⊆u.heap.keys)
    (mi : i∈ids)
    (tab : layout_ i=a)
    (rootAddr : P.page i=p)
    (same : b' p=slot)
include prep live ledger_ supp occupied mi tab rootAddr same

theorem packed_effect {lo hi : ℕ}
    (made : PackedParent c fb u v p a slot A st site_ low high d de ls cell rs j ord nav side lo hi root)
    (mark : marker v.heap a.descriptor=marker u.heap a.descriptor)
    (read : Duplex v.heap fb c.tag p (layoutAfter a ls cell rs d de j ord nav) (Cascade.packed st site_ low high))
    (pins : Numeric.Pointers (Arena.project v.heap) (newCells ls cell rs d de j) (sequence site_ low high)) :
    let F := Function.update layout_ i (layoutAfter a ls cell rs d de j ord nav)
    Hold post P b b' v.heap frame source ∧
    Ledger post P b b' v.heap frame source ids F marks ∧
    Rewrite P u.heap v.heap ids ids layout_ F marks marks (zone P layout_ marks i) (ids.erase i) ∧
    ParentPage c.tag fb (mask v.heap A) p (F i) (Cascade.packed st site_ low high) := by
  let L := layoutAfter a ls cell rs d de j ord nav
  obtain ⟨out,step⟩ := ledger_.replace (L:=L) (k:=v.heap) supp occupied mi
    (by rw [rootAddr,same];exact made.physical) (by rw [tab,rootAddr];exact made.keep)
    (by rw [tab];exact mark)
  refine ⟨supp.through ledger_ step.subset step.kept,out,step,?_⟩
  rw [Function.update_self]
  exact packed_page prep live made mark read pins

theorem divided_effect {label : ℕ}
    (made : DividedParent c fb u v p a slot A st site_ low high d de ls cell rs sl sr j other_ desc hdr ol nl or_ nr)
    (positive : 0<degree c.exponent) (full : 2*degree c.exponent≤st.arity)
    (left : Duplex v.heap fb c.tag p
      (rebuilt a a.descriptor a.header ol nl ((newCells ls cell rs d de j).take (degree c.exponent))) sl)
    (right : Duplex v.heap fb c.tag other_
      (rebuilt a desc hdr or_ nr ((newCells ls cell rs d de j).drop (degree c.exponent))) sr)
    (pins : Numeric.Pointers (Arena.project v.heap) (newCells ls cell rs d de j) (sequence site_ low high))
    (freshID : label∉ids) (active : P.active label)
    (sib : P.page label=other_) (slot_ : b' other_=Enrol.start hdr) :
    let L := rebuilt a a.descriptor a.header ol nl ((newCells ls cell rs d de j).take (degree c.exponent))
    let R := rebuilt a desc hdr or_ nr ((newCells ls cell rs d de j).drop (degree c.exponent))
    let F := twoLayouts layout_ i label L R
    ∃mr,Hold post P b b' v.heap frame source ∧
      Ledger post P b b' v.heap frame source (Insert.insert label ids) F (Function.update marks label mr) ∧
      Rewrite P u.heap v.heap ids (Insert.insert label ids) layout_ F marks (Function.update marks label mr)
        (zone P layout_ marks i) (ids.erase i) ∧
      ParentPage c.tag fb (mask v.heap A) p (F i) sl ∧
      ParentPage c.tag fb (mask v.heap A) other_ (F label) sr := by
  let L := rebuilt a a.descriptor a.header ol nl ((newCells ls cell rs d de j).take (degree c.exponent))
  let R := rebuilt a desc hdr or_ nr ((newCells ls cell rs d de j).drop (degree c.exponent))
  obtain ⟨ml,mr,prev,lo,hi,fresh,dis⟩ := made.markers prep
  have before := ledger_.marker_ _ mi
  rw [tab] at before
  obtain rfl := Word.ptr.inj (Option.some.inj (prev.symm.trans before))
  obtain ⟨out,step⟩ := ledger_.bisect (k:=v.heap) (L:=L) (R:=R) supp occupied mi freshID active
    (by rw [rootAddr,same];exact (made.storage prep).1)
    (by rw [sib,slot_];exact (made.storage prep).2)
    (by rw [tab,rootAddr];exact (made.parts prep).2.1)
    (by rw [tab,rootAddr,sib];exact (made.parts prep).2.2)
    lo hi (by rw [tab,rootAddr];exact fresh) (by rw [rootAddr,sib];exact dis)
  have ne : i≠label := fun eq => freshID (eq ▸ mi)
  refine ⟨mr,supp.through ledger_ step.subset step.kept,out,step,?_⟩
  simp only [twoLayouts,Function.update_of_ne ne,Function.update_self]
  exact divided_pages prep live made positive full left right pins

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
