module

public import DCH.Hull.ChartBucketRisePatchCascadePublishLedger
public import DCH.Hull.ChartBucketRisePatchTrioRead
import Mathlib.Tactic

/-! Moving a child seat and a directory through a registry extension requires just the four visible fields and the old page addresses. -/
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

structure Inclusion (post P : Config) : Prop where
  tag : P.tag=post.tag
  prior : ∀i,post.active i → P.active i ∧ P.page i=post.page i

structure Transfer (post P : Config) (h k : Rows 6) : Prop extends Inclusion post P where
  kept : Kept (Arena.project h) (Arena.project k)
  back : ∀i,post.active i → post.page i∈h.keys → Back P k i

theorem Transfer.hide (rel : Transfer post P h k) (A : Finset ℕ) :
    Transfer post P (mask h A) (mask k A) := by
  refine ⟨rel.toInclusion,?_,?_⟩
  · rw [mask_project,mask_project]
    intro i row rd
    rw [mask_lookup] at rd ⊢
    split at rd
    · contradiction
    · rename_i off
      rw [ite_eq_right off]
      exact rel.kept _ _ rd
  · intro j hj mem
    rw [mask_keys] at mem
    obtain ⟨old,off⟩ := Finset.mem_sdiff.mp mem
    obtain ⟨v,read,link⟩ := rel.back _ hj old
    exact ⟨v,(lookup_mask _ (by rw [(rel.prior _ hj).2];exact off)).trans read,link⟩

theorem Transfer.seat (rel : Transfer post P h k) (old : Seat post h fb y j) :
    Seat P k fb y j := by
  obtain ⟨live,addr⟩ := rel.prior _ old.live
  obtain ⟨w,hit,nil_,_⟩ := old.page
  obtain ⟨r,rd,ptr⟩ := rel.back _ old.live (Finmap.mem_of_lookup_eq_some hit)
  refine ⟨live,⟨_,rd,?_,ptr⟩,?_⟩
  · have held := rel.kept _ _ (LeafPage.data hit)
    rw [←addr,LeafPage.data rd] at held
    exact (congrFun (Option.some.inj held) 0).trans nil_
  · rw [rel.tag,addr]
    exact ⟨fun addr slot p eq key => (old.use.bound addr slot p eq key).mono rel.kept,old.use.closed.mono rel.kept⟩

theorem Transfer.table (rel : Transfer post P h k) (rows : Aligned post h fb z a) :
    Aligned P k fb z a := by
  have same : store P z=store post z := by simp only [store,tree,rel.tag]
  rw [Aligned,same]
  apply rows.imp
  intro cell e hit
  obtain ⟨y,rfl,seat,desc⟩ := hit
  refine ⟨y,by simp only [PairPage.item,PairPage.name,rel.tag],rel.seat seat,?_⟩
  rw [(rel.prior _ seat.live).2]
  exact desc.mono rel.kept

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
