module

public import DCH.Hull.ChartBucketRisePatchCascadePublishReplayStart
import Mathlib.Tactic

/-! Every terminal in the symbolic result is either the new leaf or an old label of height zero. -/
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

variable {idx' : ℕ} {ext : Rows 6} {R : Finset ℕ}

def Tips (g : ℕ→Sentinels.Symbolic.Site) (first : ℕ) : (n : ℕ) → Tier n → Prop
  | 0,y => y.1=first+1 ∨ (g y.1).height=0
  | n+1,t => ∀e∈t.2.dir.items,Tips g first n e.data

theorem old_tips (valid : Cached g₀ n t) (first : ℕ) : Tips g₀ first n t := by
  induction n with
  | zero =>
    have hit : g₀ t.1=self 0 t := valid
    exact .inr (by rw [hit];rfl)
  | succ n ih =>
    rw [Cached] at valid
    exact fun _ hit => ih (well_item valid.2 hit)

theorem new_tips
    (valid : Cached g₀ n t) (c : Config) (x : Leaf) (first j : ℕ) :
    ∀y∈(growth c x first j n t).result.elems,Tips g₀ first n y := by
  induction n generalizing j with
  | zero =>
    have prev := old_tips valid first
    unfold growth grow
    rw [Sentinels.Symbolic.growWrites]
    simp only [Sentinels.Symbolic.initial]
    split <;> simp only [BTree.Growth.elems,List.mem_cons,List.not_mem_nil,or_false] <;>
      intro y hit <;> first | (subst y;exact prev) |
        (rcases hit with rfl|rfl <;> first | exact prev | exact Or.inl rfl)
  | succ n ih =>
    rw [Cached] at valid
    have rec_ := ih (t:=Carry.child c x n t) (retrace (powers c.tag) x valid.2 []).1 t.1
    obtain ⟨_,other⟩ := context c x valid.2
    have built := other.repair (fun _ hit _ => old_tips (well_item valid.2 hit) first) rec_
    rw [Carry.growth_succ,Carry.next]
    cases choice : (fixPage c x n t (growth c x first t.1 n (Carry.child c x n t))).ret with
    | one z =>
      rw [choice] at built
      intro y hit
      obtain rfl := List.mem_singleton.mp hit
      exact fun _ h => well_item (built z List.mem_cons_self) h
    | two l r =>
      rw [choice] at built
      intro y hit
      rcases List.mem_cons.mp hit with rfl|hit
      · exact fun _ h => well_item (built l List.mem_cons_self) h
      obtain rfl := List.mem_singleton.mp hit
      exact fun _ h => well_item (built r (List.mem_cons_of_mem _ List.mem_cons_self)) h

theorem old_height (valid : Cached g₀ (height+1) nodeX)
    (hit : Internal i height nodeX) : (g₀ i).height≠0 := by
  induction height with
  | zero =>
    have id_ : i=nodeX.1 := hit
    rw [Cached] at valid
    have eq : g₀ nodeX.1=self 1 nodeX := valid.1
    rw [id_,eq]
    exact Nat.succ_ne_zero _
  | succ n ih =>
    rw [Cached] at valid
    rw [Internal] at hit
    rcases hit with rfl|⟨e,mem,seen⟩
    · have eq : g₀ nodeX.1=self (n+2) nodeX := valid.1
      rw [eq]
      exact Nat.succ_ne_zero _
    exact ih (well_item valid.2 mem) seen

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
