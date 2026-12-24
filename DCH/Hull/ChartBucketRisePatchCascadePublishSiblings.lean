module

public import DCH.Hull.ChartBucketRisePatchCascadePublishPiece
import Mathlib.Tactic

/-! The actual bottom division produces two independent pieces, with their child lists split in the same order as the symbolic repair. -/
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

variable (cut_ : Cleaved c post b epoch fb x z o a r u v A l k' j p d hd ord nav ord' nav')
include cut_

theorem Cleaved.siblings {ml mr : ℕ} {E : Finset ℕ}
    (tag : post.tag=c.tag) (same : P.tag=post.tag)
    (addr : P.page z.1=c.page z.1)
    (sibling : P.page (epoch.tree.fresh+2)=p)
    (left_ : marker v.heap a.descriptor=some (.ptr ml))
    (right_ : marker v.heap d=some (.ptr mr))
    (cached : Cached epoch.tree.extents 1 z)
    (full : 2*degree c.exponent≤z.2.arity)
    (pos : 0<degree c.exponent)
    (low : Preserves (mask v.heap (A∪envelope
      (second a r epoch j (degree c.exponent) d hd ord' nav') p mr)) (mask h E))
    (high : Preserves (mask v.heap (A∪envelope
      (ChildEdit.first a r epoch j (degree c.exponent) ord nav) (c.page z.1) ml)) (mask k E)) :
    let L := ChildEdit.first a r epoch j (degree c.exponent) ord nav
    let R := second a r epoch j (degree c.exponent) d hd ord' nav'
    Bottom post P h E fb (z.1,l) L ∧
    Bottom post P k E fb (epoch.tree.fresh+2,k') R := by
  let L := ChildEdit.first a r epoch j (degree c.exponent) ord nav
  let R := second a r epoch j (degree c.exponent) d hd ord' nav'
  let g := degree c.exponent
  obtain ⟨lhs,rhs⟩ := cut_.storage
  obtain ⟨apart,lk,rk⟩ := cut_.parts
  have ne : c.page z.1≠p := by
    intro eq
    exact apart _ List.mem_cons_self (by rw [eq];exact List.mem_cons_self)
  have len : (entries c epoch x z o).length=z.2.arity+1 := cut_.prep.length
  obtain ⟨rows,nd⟩ := cut_.ready j
  have seq : L.children ++ R.children=joined r j := List.take_append_drop g _
  rw [←seq,List.map_append,List.nodup_append] at nd
  have made := cut_.made
  obtain ⟨aL,aR⟩ := shapes cached full made.outcome
  have arL : l.arity=g := congrArg (fun s => s.arity) aL
  have arR : k'.arity=z.2.arity+1-g := congrArg (fun s => s.arity) aR
  constructor
  · refine piece tag same addr lk rk rhs right_ ne (List.forall₂_take g rows)
      (items tag cached full pos cut_.prep.length made.outcome z.1).1 nd.1 ?_
      made.ordinary made.history cut_.visible.1 (flags_match a r epoch post) low
    rw [List.length_take,len,arL]
    unfold g
    omega
  · refine piece tag same sibling rk lk lhs left_ ne.symm (List.forall₂_drop g rows)
      (items tag cached full pos cut_.prep.length made.outcome (epoch.tree.fresh+2)).2 nd.2.1 ?_
      made.ordinary' made.history' cut_.visible.2 (flags_match a r epoch post) high
    rw [List.length_drop,len,arR]

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
