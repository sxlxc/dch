module

public import DCH.Hull.ChartBucketRisePatchCascadePublishLinks
import Mathlib.Tactic

/-! The side row of an existing terminal cannot become a new page, secondary header, or registry record. -/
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

theorem side_external {v : Fin 6→Word} {e : Sentinels.Symbolic.RecordKeys.Cut}
    (steps : Admissions epoch page c m h requested post b k)
    (outside : i∉c.area m) (rd : h.lookup i=some v)
    (ptr : v 2=.ptr d)
    (key : SideAt fb c.tag h d e) :
    i∉post.area b ∧ k.lookup i=some v := by
  induction steps with
  | nil => exact ⟨outside,rd⟩
  | @add c mid post m n b h q k j hd rest blank step tail ih =>
    obtain ⟨row,hit,nil_,_,nil2,_⟩ := blank.vacant.page.header
    have off : i≠hd := by
      intro eq
      subst i
      obtain rfl := Option.some.inj (rd.symm.trans hit)
      have empty_ : v 2=.nil := nil2
      cases empty_.symm.trans ptr
    have other : i≠page j := by
      intro eq
      subst i
      obtain ⟨_,read,_,here⟩ := blank.vacant.page.ports
      obtain rfl := Option.some.inj (rd.symm.trans read)
      obtain rfl := Word.ptr.inj (ptr.symm.trans here)
      obtain ⟨l,r,w,cut,_⟩ := key.1
      obtain eq := Option.some.inj (cut.symm.trans (LeafPage.data hit))
      have empty_ : row 0=.nil := nil_
      have test := congrFun eq 0
      cases test.trans empty_
    obtain ⟨_,_,add⟩ := step.added
    have mem := Finmap.mem_of_lookup_eq_some rd
    have clear : i∉mid.area n := by
      rw [step.config,step.fleet]
      exact add.free step.slot _ mem other off outside
    apply ih clear ((step.same _ mem other).trans rd)
    rw [step.growth.tag]
    exact ⟨key.1.mono step.project,key.2⟩

theorem prior_slot
    (steps : Admissions epoch page c m h requested post b k) (hit : i∈c.pages) :
    b i=m i ∧ k.lookup (m i).header=h.lookup (m i).header := by
  induction steps with
  | nil => exact ⟨rfl,rfl⟩
  | @add c mid post m n b h q k j hd rest blank step tail ih =>
    have member : i∈mid.pages := by rw [step.pages];exact Finset.mem_insert_of_mem hit
    have old : n i=m i := by
      have ne : i≠page j := fun eq => step.slot.new (eq ▸ hit)
      rw [step.fleet,Enrol.extend,Function.update_of_ne ne]
    obtain ⟨same,keep⟩ := ih member
    rw [old] at same keep
    obtain ⟨_,rd,_⟩ := (step.before.joint.fleet.slots _ hit).header
    have off : (m i).header≠page j := by
      intro same
      apply step.slot.free
      rw [←same]
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨_,hit,Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩)
    exact ⟨same,keep.trans (step.same _ (Finmap.mem_of_lookup_eq_some rd) off)⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
