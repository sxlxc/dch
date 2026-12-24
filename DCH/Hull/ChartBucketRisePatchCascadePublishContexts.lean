module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterDispatch
import Mathlib.Tactic

/-! The repair operation reuses unaffected children and installs exactly the chosen replacement operands in its page context. -/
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

theorem packed {xs : List (Sentinels.Symbolic.Item (Tier n))} {size : ℕ}
    (start_ : H t) (ok : ∀e∈xs,Well n H (.tip e)) :
    Well n H (Sentinels.Symbolic.Store.pack (Sentinels.Symbolic.entry n t) xs size).ret.dir := by
  apply Well.collapse (Well.tip start_)
  intro q hq
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
  exact ok e he

structure Others (c : Config) (x : Leaf) (n : ℕ) (t : Tier (n+1)) (rows : List ℕ) : Prop where
  order_ : (nodes (n+1) t).Perm (t.1::(nodes n (Carry.child c x n t)++rows))
  close : ∀H : Tier n → Prop,
    (∀e∈t.2.dir.items, (∀i∈nodes n e.data,i∈rows) → H e.data) →
    ∀q,Well n H q → Well n H (Sentinels.Symbolic.Page.close (Up.focus c x n t).path q).ret

theorem context
    (c : Config) (x : Leaf) (ok : Well n G v₀.2.dir) : ∃rows,Others c x n v₀ rows := by
  obtain ⟨ls,rs,old,next⟩ := contexts c x (t:=v₀) ok
  refine ⟨cluster n (ls++rs),?_,?_⟩
  · rw [nodes,old]
    exact List.Perm.cons _ (cluster_middle ls rs _)
  intro H rest q ready
  have all_ := (ok.weaken (cond:=fun _ => True) (fun _ _ => trivial)).closed (powers c.tag) x []
    (fun _ arg => arg) (ready.weaken (fun _ _ => trivial))
  apply well_map all_
  intro y _ hit
  have same : (Sentinels.Symbolic.entry n y).data=y := by cases n <;> rfl
  rw [←same]
  change Sentinels.Symbolic.entry n y∈(Sentinels.Symbolic.Page.close (Up.focus c x n v₀).path q).ret.items at hit
  rw [next] at hit
  rcases List.mem_append.mp hit with lo|tail
  · apply rest _ (by rw [old];exact List.mem_append_left _ lo)
    exact fun _ mem => List.mem_flatMap.mpr ⟨_,List.mem_append_left _ lo,mem⟩
  rcases List.mem_append.mp tail with mem|hi
  · exact well_item ready mem
  apply rest _ (by rw [old];exact List.mem_append_right _ (List.mem_cons_of_mem _ hi))
  exact fun _ mem => List.mem_flatMap.mpr ⟨_,List.mem_append_right _ hi,mem⟩

theorem Others.repair
    (other : Others c x n v₀ rows)
    (rest : ∀e∈v₀.2.dir.items, (∀i∈nodes n e.data,i∈rows) → H e.data)
    (entries : ∀y∈gr.result.elems,H y) :
    ∀s∈(fixPage c x n v₀ gr).ret.elems,Well n H s.dir := by
  unfold fixPage
  have build := other.close H rest
  cases eq : gr.result with
  | one y =>
    rw [eq] at entries
    intro s mem
    obtain rfl := List.mem_singleton.mp mem
    exact build _ (.tip (entries _ List.mem_cons_self))
  | two l r =>
    rw [eq] at entries
    have lo := entries l List.mem_cons_self
    have hi := entries r (List.mem_cons_of_mem _ List.mem_cons_self)
    have valid := build _ (.link (.tip lo) (.tip hi))
    have choices := valid.collect [] (by simp)
    simp only [BTree.Growth.map,Sentinels.Symbolic.Store.repair]
    split
    · intro s mem
      obtain rfl := List.mem_singleton.mp mem
      exact packed lo choices
    intro s mem
    rcases List.mem_cons.mp mem with rfl|hit
    · exact packed lo (fun _ h => choices _ (List.mem_of_mem_take h))
    obtain rfl := List.mem_singleton.mp hit
    exact packed hi (fun _ h => choices _ (List.mem_of_mem_drop h))

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
