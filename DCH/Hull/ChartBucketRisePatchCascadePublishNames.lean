module

public import DCH.Hull.ChartBucketRisePatchCascadePublishCache
import Mathlib.Tactic

/-! All previous names and the new terminal survive the symbolic insertion. The fresh counter strictly advances on a miss. -/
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

theorem bump
    (miss : order c x n t≠.eq) (first j : ℕ) :
    first+1<(growth c x first j n t).fresh := by
  induction n generalizing j with
  | zero =>
    rw [order_leaf] at miss
    unfold growth grow
    rw [Sentinels.Symbolic.growWrites]
    simp only [Sentinels.Symbolic.initial]
    split
    · contradiction
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_self _
  | succ n ih =>
    rw [order_node] at miss
    have below := ih miss t.1
    rw [Carry.growth_succ,Carry.next]
    cases (fixPage c x n t (growth c x first t.1 n (Carry.child c x n t))).ret with
    | one => exact below
    | two => exact lt_trans below (Nat.lt_succ_self _)

section Real
open BTree BTree.Addressed

theorem allocated {g : ℕ} (hg : 2≤g) (x : ℝ) (s : BTree.Addressed.State) (ok : s.Valid g)
    (i : ℕ) (above : s.fresh< i) (below : i<(BTree.Addressed.add g x s).ret.1.fresh) :
    i∈(BTree.Addressed.add g x s).ret.1.root.labels := by
  cases s with | mk tree_ n =>
  cases tree_ with
  | empty =>
    change n< i at above
    change i<n+1 at below
    omega
  | live h t =>
    let step := (BTree.Addressed.grow g x n (n+1) h t).ret
    have member : i∈forest h step.result := by
      have count := (BTree.Addressed.identity hg t ok.1 n (n+1) x).2 i
      apply List.count_pos_iff.mp
      change (forest h step.result).count i=(labels h t).count i+
        (if n+1≤ i ∧ i<step.fresh then 1 else 0) at count
      rw [count,ite_eq_left ⟨above,below⟩]
      omega
    change i∈(match step.result with
      | .one b => BTree.Addressed.Root.live h b
      | .two a b => .live (h+1) (BTree.Addressed.pair n a b)).labels
    have get (k : BTree.Addressed.Tree h) : (BTree.Addressed.entry h k).data=k := by cases h <;> rfl
    cases eq : step.result with
    | one =>
      rw [eq] at member
      simpa [forest,Growth.elems,BTree.Addressed.Root.labels] using member
    | two =>
      rw [eq] at member
      apply List.mem_cons_of_mem
      simpa [forest,Growth.elems,BTree.Addressed.pair,BTree.Store.entries,Directory.link,
        Directory.page,Page.entries,get] using member

end Real

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
