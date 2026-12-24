module

public import DCH.Hull.ChartBucketRisePatchCascadePublishOverflow
import Mathlib.Tactic

/-! Recover the marker and the new sibling slot for the actual physical parent edit. -/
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

variable {labels : Finset ℕ} {layout' : ℕ→Layout} {marks' : ℕ→ℕ}

variable {labels' : Finset ℕ} {layouts : ℕ→Layout} {numbers : ℕ→ℕ}
    {E F B : Finset ℕ} {gr' : Carry.Results (height+1)}

variable {pg : ℕ→ℕ} {ev : Sentinels.Symbolic.Event} {events : List Sentinels.Symbolic.Event}
open Split.Log (Raw Region)

variable {st : Entries} {site_ : Carry.Focus} {low high : Element} {ls rs : List Cell}
  {cell : Cell} {depth : ℕ} {sl sr : Entries} {other_ desc hdr : ℕ} {ol nl or_ nr : List ℕ}
open Numeric (Duplex)

variable (site : AtParent c post P m b b' own frame source epoch fb ids layout_ marks A B u.heap labels
      layout' marks' remaining above E F height parent x pg lhs rhs)
    (prep : Prepared c fb u (c.page parent.1) (layout_ parent.1) (m (c.page parent.1)) F marker_
      (namedStore c c.page (height+1) parent) (namedFocus c c.page x (height+1) parent)
      (key c pg (height+1) lhs) (key c pg (height+1) rhs) d de ls cell rs)
    (live : F⊆u.heap.keys)
    (keep : Preserves (mask u.heap E) (mask v.heap F))
    (pins : ∀i,Numeric.Pointers (Arena.project v.heap) (newCells ls cell rs d de i)
      (sequence (namedFocus c c.page x (height+1) parent)
        (key c pg (height+1) lhs) (key c pg (height+1) rhs)))
include site prep live keep pins

set_option maxRecDepth 4096 in
theorem AtParent.outcome
    (done : Step c fb u v (c.page parent.1) (layout_ parent.1) (m (c.page parent.1)) F
      (namedStore c c.page (height+1) parent) (namedFocus c c.page x (height+1) parent)
      (key c pg (height+1) lhs) (key c pg (height+1) rhs) d de ls cell rs)
    (made : StandingOutput c fb u v (c.page parent.1) (layout_ parent.1) (m (c.page parent.1)) F
      (namedStore c c.page (height+1) parent) (namedFocus c c.page x (height+1) parent)
      (key c pg (height+1) lhs) (key c pg (height+1) rhs) d de ls cell rs)
    (prior : ∀i∈ids,i<epoch.tree.fresh)
    (fresh_ : Carry.Fresh epoch.tree.fresh (height+1) (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)))
    (positive : 0<degree c.exponent)
    (add : Admissions epoch page post b h requested P b' k)
    (later : Kept (Arena.project (mask v.heap F)) (Arena.project h))
    (supplied : 2*degree c.exponent≤parent.2.arity → let label := (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)).fresh
      label∈requested ∧ v.reg 45=.ptr (page label)) :
    ∃labels' layouts numbers,March c post P m b b' own frame source epoch fb ids layout_ marks A B v.heap labels' layouts numbers above F (height+1)
      (growth c x epoch.tree.fresh j (height+2) parent) := by
  rcases made with ⟨room,i,ord,nav,side,lo,hi,root,out,shown⟩ |
    ⟨full,sl,sr,i,other_,desc,hdr,ol,nl,or_,nr,out,left,right⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,mark,_⟩ :=
      done.result.resolve_right (fun bad => Nat.not_lt_of_ge bad.1 room)
    exact site.accept prep live keep (pins i) out room mark shown
  obtain ⟨mem,ptr⟩ := supplied full
  have addr := Word.ptr.inj (ptr.symm.trans out.right_)
  have away : other_∉F := fun hit =>
    Flat.off (Payload.kept (out.parts prep).2.2 (live_mask prep.free live hit)) List.mem_cons_self
  have valid := incoming_slot add mem addr (out.storage prep).2 away later
  exact site.overflow prep live keep (pins i) out positive full left right
    ⟨site.active.roster.not_fresh fresh_ prior,valid⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
