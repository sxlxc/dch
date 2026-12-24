module

public import DCH.Hull.ChartBucketRisePatchCascadePublishRange
import Mathlib.Tactic

/-! Propagate exact extent publications through each parent, including split parents. -/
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

theorem RecordBase (g : ℕ→Sentinels.Symbolic.Site) (x : Leaf) (side : Ordering) {leaf : Tier 0}
    (small : leaf.1<first) :
    let out := Sentinels.Symbolic.initial x leaf (first+1) side
    Recorded g (nodes 0 leaf) first 0 out.batch out.writes := by
  have lt : first+1≠leaf.1 := by omega
  have gt := lt.symm
  cases side <;>
    constructor <;>
    simp [Sentinels.Symbolic.initial,Sentinels.Symbolic.writeRoots,BTree.Growth.elems,nodes,Range,Rich,Cached,
      Sentinels.Symbolic.self,Sentinels.Symbolic.publish,lt,gt]

theorem through
    (well : Well n (Cached g₀ n) v₀.2.dir)
    (unique : (nodes (n+1) v₀).Nodup)
    (small : ∀i∈nodes (n+1) v₀,i<first)
    (child : Recorded g₀ (nodes n (Carry.child c x n v₀)) first n batch wr)
    (j : ℕ) :
    let top := Carry.next c x j n v₀ batch
    Recorded g₀ (nodes (n+1) v₀) first (n+1) top (writeRoots (n+1) top.result wr) := by
  let z := Carry.child c x n v₀
  let old := cluster n v₀.2.dir.items
  obtain ⟨rows,order_⟩ := context c x well
  have prior : (nodes n z++rows).Perm old := (List.Perm.cons_inv order_.order_).symm
  have disjoint := (List.nodup_cons.mp (order_.order_.nodup_iff.mp unique)).2.disjoint
  have lower {i} (mem : i∈old) : i<first := small _ (List.mem_cons_of_mem _ mem)
  have include_ (i) (hit : i∈nodes n z) : i∈old := prior.mem_iff.mp (List.mem_append_left _ hit)
  have rest_ (i) (hit : i∈rows) : i∈old := prior.mem_iff.mp (List.mem_append_right _ hit)
  change Recorded _ (v₀.1::old) _ _ _ _
  apply next_record j (fun _ => lower) (List.nodup_cons.mp unique).1 (small _ List.mem_cons_self)
    child.enough (fun _ mem => (child.scope _ mem).inc include_ le_rfl)
  apply order_.repair
  · intro e hit part
    refine ⟨cache_map (well_item well hit) ?_,fun _ mem => Or.inl (rest_ _ (part _ mem))⟩
    intro i mem
    exact away child (fun bad => disjoint bad (part _ mem)) (lower (rest_ _ (part _ mem))).le
  · intro t hit
    obtain ⟨cache,scope⟩ := child.ready t hit
    exact ⟨cache,fun _ mem => (scope _ mem).inc include_ le_rfl⟩

theorem recorded
    (c : Config) (x : Leaf) (j : ℕ)
    (ok : Cached g₀ n t) (unique : (nodes n t).Nodup) (small : ∀i∈nodes n t,i<first) :
    Recorded g₀ (nodes n t) first n (growth c x first j n t) (grow c x first j n t).ret.writes := by
  induction n generalizing j with
  | zero =>
    unfold growth grow
    rw [Sentinels.Symbolic.growWrites]
    exact RecordBase g₀ x _ (small _ List.mem_cons_self)
  | succ n ih =>
    rw [Cached] at ok
    have sub (i) (mem : i∈nodes n (Carry.child c x n t)) : i∈nodes (n+1) t :=
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,(focus_item c x ok.2 []).1,mem⟩)
    obtain ⟨rows,order_⟩ := context c x ok.2
    have clean := (List.nodup_cons.mp (order_.order_.nodup_iff.mp unique)).2.of_append_left
    have rec_ := ih t.1 (retrace (powers c.tag) x ok.2 []).1 clean (fun i mem => small i (sub _ mem))
    have done := through (c:=c) (x:=x) ok.2 unique small rec_ j
    unfold growth grow
    rw [Sentinels.Symbolic.growWrites]
    exact done

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
