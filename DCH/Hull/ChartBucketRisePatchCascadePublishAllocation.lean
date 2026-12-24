module

public import DCH.Hull.ChartBucketRisePatchCascadePublishStability
import Mathlib.Tactic

/-! A single split replaces the original page and inserts its sibling while retaining every unrelated local view. -/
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

variable {mr : ℕ}

/-- Replace the parent and insert the new page, without disturbing unrelated assignments. -/
def twoLayouts (layout_ : ℕ→Layout) (i j : ℕ) (L R : Layout) :=
  Function.update (Function.update layout_ i L) j R

theorem Ledger.divide
    (old : Ledger post P b b' h frame source ids layout_ marks)
    (supp : Hold post P b b' h frame source)
    (mi : i∈ids) (mj : j∉ids)
    (kept : Preserves ((layout_ i).kept (P.page i) h) k)
    (left : FreshPage post P b b' h k (zone P layout_ marks i) i L (marks i))
    (right : FreshPage post P b b' h k (zone P layout_ marks i) j R mr)
    (clear : Disjoint (envelope L (P.page i) (marks i)) (envelope R (P.page j) mr)) :
    let layout' := twoLayouts layout_ i j L R
    let marks' := Function.update marks j mr
    Ledger post P b b' k frame source (Insert.insert j ids) layout' marks' ∧
    Rewrite P h k ids (Insert.insert j ids) layout_ layout' marks marks'
      (zone P layout_ marks i) (ids.erase i) := by
  let F := twoLayouts layout_ i j L R
  let M := Function.update marks j mr
  have ne : i≠j := fun eq => mj (eq ▸ mi)
  have which (r) (hit : r∈Insert.insert j ids) (off : r∉ids.erase i) : r=i ∨ r=j := by
    rcases Finset.mem_insert.mp hit with eq|hit
    · exact .inr eq
    exact .inl (Classical.byContradiction fun diff => off (Finset.mem_erase.mpr ⟨diff,hit⟩))
  have new_ (r) (hit : r∈Insert.insert j ids) (off : r∉ids.erase i) :
      FreshPage post P b b' h k (zone P layout_ marks i) r (F r) (M r) := by
    rcases which r hit off with eq|eq
    · subst r;simpa only [F,M,twoLayouts,Function.update_of_ne ne,Function.update_self] using left
    · subst r;simpa only [F,M,twoLayouts,Function.update_self] using right
  have step : Rewrite P h k ids (Insert.insert j ids) layout_ F marks M (zone P layout_ marks i) (ids.erase i) := by
    refine ⟨?_,one_zone mi,Finset.erase_subset ..,?_,?_,fun _ hit off => (new_ _ hit off).confined⟩
    · rw [kept_eq] at kept
      exact fun _ _ rd => kept _ _ (mask_subset (Finset.subset_insert _ _) _ _ _ rd)
    · apply Finset.disjoint_left.mpr
      intro r hit bad
      obtain ⟨t,mem,inside⟩ := Finset.mem_biUnion.mp hit
      obtain ⟨diff,prior⟩ := Finset.mem_erase.mp mem
      exact Finset.disjoint_left.mp (old.split t prior i mi diff) inside bad
    · intro r hit
      obtain ⟨diff,mem⟩ := Finset.mem_erase.mp hit
      have neq : r≠j := fun eq => mj (eq ▸ mem)
      simp only [F,M,twoLayouts,Function.update_of_ne neq,Function.update_of_ne diff,and_self]
  refine ⟨old.edited supp step new_ ?_,step⟩
  intro r hr free t ht off diff
  have ls : zone P F M i=envelope L (P.page i) (marks i) := by
    simp only [zone,F,M,twoLayouts,Function.update_of_ne ne,Function.update_self]
  have rs : zone P F M j=envelope R (P.page j) mr := by
    simp only [zone,F,M,twoLayouts,Function.update_self]
  rcases which r hr free with eq|eq <;> rcases which t ht off with eq'|eq' <;>
    subst r <;> subst t
  · exact False.elim (diff rfl)
  · rw [ls,rs];exact clear
  · rw [ls,rs];exact clear.symm
  · exact False.elim (diff rfl)

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
