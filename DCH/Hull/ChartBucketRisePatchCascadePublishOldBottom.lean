module

public import DCH.Hull.ChartBucketRisePatchCascadePublishParentEffects
import Mathlib.Tactic

/-! A leaf directory outside the changed path can be reused before the admission pass. -/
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

theorem old_bottom
    (old : LocalBottom c m h source fb z a)
    (prior_ : FleetHeaders c m (mask h (images c m)))
    (current : FleetHeaders post b (mask k A))
    (grow_ : Growth c post i)
    (incl : Inclusion post P)
    (save : Preserves (mask h (images c m)) (mask k A)) :
    Bottom post P k A fb z a := by
  obtain ⟨tab,⟨w₀,shown⟩,bound⟩ := old
  have live := (grow_.active _).mpr (Or.inr tab.active)
  have eq := (incl.prior _ live).2
  have same := grow_.address _ tab.active
  have moved := shown.move prior_ current grow_ save
  have view_ := tab.table
  have rows : Aligned post (masked a (P.page z.1) k A) fb z a := by
    have same_ : store post z=store c z := by simp only [store,tree,grow_.tag]
    rw [Aligned,same_,eq,same]
    have mixed : Preserves (masked a (c.page z.1) h (images c m)) (masked a (c.page z.1) k A) := by
      rw [←kept_mask,←kept_mask]
      exact a.mono _ save
    exact relabel_rows grow_ tab.align mixed
  refine ⟨view_.ordinary,?_,view_.measured,view_.distinct,rows,physicalSlots post (mask k A) 0,?_,?_⟩
  · simpa only [store,tree,incl.tag,grow_.tag] using view_.history
  · rw [Display] at moved
    obtain ⟨_,⟨side,rfl,⟨⟨row,rt,rd,ptr,raw⟩,⟨hi,nav⟩,edge⟩⟩,_⟩ := moved
    rw [eq]
    refine ⟨⟨rt,side,_,hi,_,⟨_,LeafPage.data rd,ptr⟩,⟨_,LeafPage.data rd,current _ live _ rd⟩,edge,
      raw,nav⟩,?_⟩
    have q₀ := bound.more save
    unfold ReadyRoot at q₀
    rw [Carry.key_node,Carry.datum] at q₀
    rw [show store post z=namedSide post z.2 from rfl,namedSide,Carry.datum_eq,Carry.datum,same,grow_.tag]
    exact q₀
  · intro e he
    obtain ⟨_,_,y,rfl,seat,_⟩ := aligned rows he
    rw [←kept_mask] at seat
    have full := seat.mono (a.subset _ _)
    refine ⟨y,rfl,?_⟩
    rw [show (PairPage.item post y).data=tree post 0 y from rfl,seat_slot full]
    exact full

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
