module

public import DCH.Hull.ChartBucketRisePatchCascadePublishThrough
import Mathlib.Tactic

/-! The changed root and all descendants use the exact extent map of the symbolic insertion. -/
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

theorem crown_cache
    (small : ∀i∈rows,i<first)
    (old : Recorded g₀ rows first n batch wr) {a r : Tier n}
    (two : batch.result=.two a r) :
    let top := Sentinels.Symbolic.pair first a r
    Cached (Sentinels.Symbolic.publish g₀ (Sentinels.Symbolic.self (n+1) top::wr)) (n+1) top := by
  let top := Sentinels.Symbolic.pair first a r
  let g := Function.update (Sentinels.Symbolic.publish g₀ wr) first (Sentinels.Symbolic.self (n+1) top)
  have received (z) (hit : z∈batch.result.elems) : Cached g n z := by
    obtain ⟨good,mem⟩ := old.ready _ hit
    refine cache_map good ?_
    intro i hi
    have off : i≠first := (mem i hi).elim (fun old => (small _ old).ne) (fun h => h.1.ne')
    exact Function.update_of_ne off ..
  change Cached g (n+1) top
  rw [Cached]
  refine ⟨Function.update_self ..,.link (.tip (received a ?_)) (.tip (received r ?_))⟩
  · rw [two];exact List.mem_cons_self
  · rw [two];exact List.mem_cons_of_mem _ List.mem_cons_self

theorem root_cached {u : Tier (n+1)}
    (root_ : epoch.tree.root=.live (height+1) nodeX)
    (cached : Cached epoch.tree.extents (height+1) nodeX)
    (logical : Packet.Current c epoch)
    (eq : (Split.staged c epoch x).tree.root=.live (n+1) u) :
    Cached (Split.staged c epoch x).tree.extents (n+1) u := by
  have unique : (nodes (height+1) nodeX).Nodup := by
    simpa only [root_,Sentinels.Symbolic.Root.nodes] using SymbolicPath.unique logical
  have small (i) (hi : i∈nodes (height+1) nodeX) : i<epoch.tree.fresh :=
    older_node logical i (by rw [root_];exact hi)
  have prior := recorded c x epoch.tree.fresh cached unique small
  have ready := prior.ready
  unfold growth grow at ready
  simp only [Split.staged,Split.changed,Sentinels.Symbolic.put,root_] at eq ⊢
  cases result : (growth c x epoch.tree.fresh epoch.tree.fresh (height+1) nodeX).result with
  | one t =>
    unfold growth grow at result
    rw [result] at ready eq ⊢
    cases eq
    exact (ready _ List.mem_cons_self).1
  | two l r =>
    have ok := crown_cache small prior result
    unfold growth grow at result
    rw [result] at eq ⊢
    cases eq
    exact ok

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
