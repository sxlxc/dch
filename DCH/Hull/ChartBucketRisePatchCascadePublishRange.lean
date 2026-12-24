module

public import DCH.Hull.ChartBucketRisePatchCascadePublishContexts
import Mathlib.Tactic

/-! Certified address ranges for the extent publications of a grown subtree. -/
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

def Range (old : List ℕ) (first fresh_ i : ℕ) := i∈old ∨ first< i ∧ i<fresh_

def Rich (g : ℕ→Sentinels.Symbolic.Site) (old : List ℕ) (first fresh_ n : ℕ) (t : Tier n) :=
  Cached g n t ∧ ∀i∈nodes n t,Range old first fresh_ i

structure Recorded (g : ℕ→Sentinels.Symbolic.Site) (old : List ℕ) (first n : ℕ)
    (result : Sentinels.Symbolic.Batch n) (writes : List Sentinels.Symbolic.Site) : Prop where
  enough : first<result.fresh
  scope : ∀s∈writes,Range old first result.fresh s.addr
  ready : ∀t∈result.result.elems,Rich (Sentinels.Symbolic.publish g writes) old first result.fresh n t

theorem away
    (old : Recorded g₀ rows first n batch wr)
    (out : i∉rows) (small : i≤first) : Sentinels.Symbolic.publish g₀ wr i=g₀ i := by
  have all_ := old.scope
  clear old
  induction wr with
  | nil => rfl
  | cons s zs ih =>
    have ne : i≠s.addr := by
      intro eq
      have mem := all_ _ List.mem_cons_self
      rw [←eq] at mem
      exact mem.elim out (fun lt => Nat.not_lt_of_ge small lt.1)
    rw [Sentinels.Symbolic.publish,Function.update_of_ne ne]
    exact ih (fun _ h => all_ _ (List.mem_cons_of_mem _ h))

theorem Range.inc {a b : ℕ} (hit : Range rows first a i)
    (larger : ∀j∈rows,j∈valid) (le : a≤b) : Range valid first b i :=
  hit.imp (larger _) (fun h => ⟨h.1,lt_of_lt_of_le h.2 le⟩)

theorem Rich.upper {max_ : ℕ}
    (good : Well n (Rich g₀ rows first fresh_ n) shelf.dir)
    (scope : ∀i,Range rows first fresh_ i → Range valid first max_ i)
    (member : Range valid first max_ addr)
    (top : g₁ addr=self (n+1) (addr,shelf))
    (same : ∀i,Range rows first fresh_ i → g₁ i=g₀ i) :
    Rich g₁ valid first max_ (n+1) (addr,shelf) := by
  constructor
  · rw [Cached]
    refine ⟨top,good.weaken (fun child item => cache_map item.1 ?_)⟩
    exact fun i hi => same _ (item.2 i hi)
  intro j hit
  rcases List.mem_cons.mp hit with rfl|mem
  · exact member
  obtain ⟨e,he,here⟩ := List.mem_flatMap.mp mem
  exact scope _ ((well_item good he).2 _ here)

theorem next_record {stores : BTree.Growth (Sentinels.Symbolic.Store (Tier n))}
    (j : ℕ)
    (earlier : ∀i∈rows,i<first) (off : addr∉rows) (small : addr<first)
    (enough : first<batch.fresh)
    (scope : ∀s∈wr,Range rows first batch.fresh s.addr)
    (good : ∀s∈stores.elems,Well n (Rich (Sentinels.Symbolic.publish g₀ wr) rows first batch.fresh n) s.dir) :
    let out := Sentinels.Symbolic.attach addr j batch stores
    Recorded g₀ (addr::rows) first (n+1) out (writeRoots (n+1) out.result wr) := by
  have here {i} (hit : Range rows first batch.fresh i) : i≠addr ∧ i<batch.fresh := by
    rcases hit with old|⟨lo,hi⟩
    · exact ⟨fun eq => off (eq ▸ old),lt_trans (earlier _ old) enough⟩
    exact ⟨by omega,hi⟩
  have narrow {k i} (le : batch.fresh≤k) (hit : Range rows first batch.fresh i) :
      Range (addr::rows) first k i :=
    hit.inc (fun _ h => List.mem_cons_of_mem _ h) le
  have current (k) : Range (addr::rows) first k addr := Or.inl List.mem_cons_self
  cases stores with
  | one s =>
    refine ⟨enough,?_,?_⟩
    · intro z h
      rcases List.mem_cons.mp h with rfl|hit
      · exact current _
      exact narrow le_rfl (scope z hit)
    intro t hit
    obtain rfl := List.mem_singleton.mp hit
    apply Rich.upper (good s List.mem_cons_self) (fun _ => narrow le_rfl) (current _)
    · exact Function.update_self ..
    exact fun _ h => Function.update_of_ne (here h).1 ..
  | two s r =>
    have recent : Range (addr::rows) first (batch.fresh+1) batch.fresh :=
      Or.inr ⟨enough,Nat.lt_succ_self _⟩
    refine ⟨lt_trans enough (Nat.lt_succ_self _),?_,?_⟩
    · intro z h
      rcases List.mem_cons.mp h with rfl|hit
      · exact current _
      rcases List.mem_cons.mp hit with rfl|mem
      · exact recent
      exact narrow (Nat.le_succ _) (scope _ mem)
    have direct := lt_trans small enough
    intro t hit
    rcases List.mem_cons.mp hit with rfl|mem
    · apply Rich.upper (good s List.mem_cons_self) (fun _ => narrow (Nat.le_succ _)) (current _)
      · exact Function.update_self ..
      exact fun _ h => (Function.update_of_ne (here h).1 ..).trans
        (Function.update_of_ne (here h).2.ne ..)
    obtain rfl := List.mem_singleton.mp mem
    apply Rich.upper (good r (List.mem_cons_of_mem _ List.mem_cons_self)) (fun _ => narrow (Nat.le_succ _)) recent
    · exact (Function.update_of_ne direct.ne' ..).trans (Function.update_self ..)
    exact fun _ h => (Function.update_of_ne (here h).1 ..).trans
      (Function.update_of_ne (here h).2.ne ..)

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
