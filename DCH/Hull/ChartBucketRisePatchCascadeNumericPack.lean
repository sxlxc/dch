module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericRows
import Mathlib.Tactic

/-! Re-run the page arena proof with only the needed operand rows visible. Determinism identifies the ordinary allocation and result pointer with the actual run. -/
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

variable {r' : Splice} {B : Finset ℕ}

open Sentinels.Symbolic (nodes powers)
open SymbolicPath (Snapshot)
variable {tX : Tier n} {yT : Tier (height+1)}

variable {marks : ℕ→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store ℕ} {tag : Point→ℕ}
open NavigationSpliceRepack (hide)
open PageResidentMachine (item)
open PageEditMachine (keyRow descRow)
open QueryPageMachine (endpoint)
open BTree.Addressed.DirectoryMachine (Stored)
variable {h₀ h₁ h₂ : Rows 4} {lo hi root_ : ℕ}

namespace Numeric
open NavigationCommit (core ParentTip)
open NavigationRetirement (Owned)
open PagePackMachine (Forest)
open Arena (clearedRows)
open NavigationSpliceRepack (projected)
variable {α : Type} {addr flag : α→ℕ}
  {s₀ s₁ s₂ : NavigationPageArena.Mem}
  {fallback : Item α} {xs : List (Item α)} {arity : ℕ}
  {prev old : List ℕ} {cell hd_ : ℕ} {head : Word}
  {image : Incremental.ResidentBase.Image}

def Replayed (addr : α→ℕ) (base heap : Rows 4) (ord : List ℕ) (fallback : Item α)
    (xs : List (Item α)) (arity i : ℕ) (w : Word) (d : ℕ) : Prop :=
  ∀{z k : Rows 4},Kept z base → Kept z k →
    Ref addr z (.tip fallback) i → Forest addr z w (xs.map Page.tip) →
    (∀j∈ord,∀r,heap.lookup j=some r → k.lookup j=some r) →
    Ref addr k (Sentinels.Symbolic.RecordKeys.Store.pack fallback xs arity).ret.dir d

theorem replay {time peak}
    (receipt : Owned s₀.heap d prev) (durable : d∉prev)
    (page : ∃ row,s₀.heap.lookup p=some row ∧ row 3=.ptr d) (dest : s₀.reg 45=.ptr p)
    (live : (p::d::hd::old).toFinset⊆(clearedRows s₀.heap prev).keys)
    (ptr : s₀.reg 17=w) (whenEmpty : xs=[] → s₀.reg 14=.ptr i)
    (call : NavigationPageArena.program.Runs s₀ s₁ time peak)
    (fresh : ord.toFinset=s₁.heap.keys\(clearedRows s₀.heap prev).keys)
    (result : s₁.reg 0=.ptr cell) :
    Replayed addr (core (clearedRows s₀.heap prev) p d hd old) (Arena.project s₁.heap)
      ord fallback xs arity i w cell := by
  intro z k sub keep pin stream local_
  let h := clearedRows s₀.heap prev
  let extra := (h.keys\z.keys).toList
  have valid : (p::d::hd::extra).toFinset⊆h.keys := by
    intro j hj
    simp only [List.mem_toFinset,List.mem_cons] at hj
    rcases hj with rfl|rfl|rfl|mem
    · exact live (by simp)
    · exact live (by simp)
    · exact live (by simp)
    simp only [extra,Finset.mem_toList,Finset.mem_sdiff] at mem
    exact mem.1
  have same : Kept z (core h p d hd extra) := by
    intro j row rd
    have read := sub _ _ rd
    rw [NavigationPageArena.flat,Arena.clearedRows_lookup] at read ⊢
    split at read
    · contradiction
    rename_i off
    have hit : j∈z.keys := Finmap.mem_of_lookup_eq_some rd
    have no : j∉p::d::hd::extra := by
      simp only [List.mem_cons,not_or] at off
      simp [extra,off,hit]
    rw [ite_eq_right no];exact read
  obtain ⟨t,_,_,go,ptr_,_,_,num,_,_,_,_,back,_⟩ :=
    NavigationPageArena.renew_runs addr s₀ fallback xs arity p d hd extra prev
      receipt durable page dest valid (pin.mono same) (stream.mono same) ptr whenEmpty
  obtain rfl := PairPage.identical call go
  obtain rfl := Word.ptr.inj (result.symm.trans ptr_)
  apply num.mono
  intro j row rd
  rw [NavigationPageArena.flat,Arena.clearedRows_lookup] at rd
  split at rd
  · contradiction
  rename_i off
  by_cases present : j∈h.keys
  · simp only [List.mem_cons,not_or,extra,Finset.mem_toList,Finset.mem_sdiff] at off
    have hit : j∈z.keys := by by_contra no;exact off.2.2.2 ⟨present,no⟩
    obtain ⟨v,prev⟩ := Finmap.mem_iff.mp hit
    have read := sub _ _ prev
    rw [NavigationPageArena.flat] at read
    obtain ⟨r,before_,eq⟩ := LeafPage.Numeric.physical (localKept _ _ _ _ read)
    have curr := back j r off.2.1 before_
    rw [Arena.project_lookup,curr,Option.map_some,eq] at rd
    exact rd ▸ keep _ _ prev
  · apply local_ j _ _ rd
    rw [←List.mem_toFinset,fresh]
    have hit : j∈(Arena.project (F:=4) s₁.heap).keys := Finmap.mem_of_lookup_eq_some rd
    rw [Arena.project_keys] at hit
    exact Finset.mem_sdiff.mpr ⟨hit,present⟩

end Numeric

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
