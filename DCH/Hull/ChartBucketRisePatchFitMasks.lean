module

public import DCH.Hull.ChartBucketRisePatchFitLayers
import Mathlib.Tactic

/-! The new bottom may reuse retired cells, and all disjoint old layout masks remain disjoint. -/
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

theorem located_reopen
    (old : List.Forall₂ (Located c h fb keys) cs es) (j : ℕ) :
    List.Forall₂ (Located (reopen c j) h fb keys) cs es := by
  refine old.imp ?_
  intro p e row
  obtain ⟨y,rfl,seat,ptr⟩ := row
  exact ⟨y,rfl,⟨seat.live,seat.page,seat.use⟩,ptr⟩

theorem writable_reopen (old : Writable c m h source fb z a) (j : ℕ) :
    Writable (reopen c j) m h source fb z a := by
  obtain ⟨active,stored,tab,align⟩ := old
  exact ⟨active,⟨stored.physical,stored.private_,stored.tip⟩,
    ⟨tab.resident,tab.spine,tab.head,tab.distinct,tab.measured,tab.ordinary,
      tab.history,tab.live,tab.keys,tab.canonical,located_reopen tab.alignment j⟩,located_reopen align j⟩

theorem Data.reopen_at
    (data : Data c m h source fb first height parent a) (j : ℕ) :
    Data (reopen c j) m h source fb first height parent a := by
  exact ⟨data.active,⟨data.stored.physical,data.stored.private_,data.stored.tip⟩,
    data.ordinary,data.history,data.length,data.distinct,data.source_,data.young,data.canonical,
    fun page_ agree => data.children page_ agree⟩

theorem Layer.reopen_at
    (layers : Layer c m h source epoch fb ids layout_ height nodeX) (j : ℕ) :
    Layer (reopen c j) m h source epoch fb ids layout_ height nodeX := by
  induction height with
  | zero =>
    rw [Layer] at layers ⊢
    obtain ⟨mem,checked,tab⟩ := layers
    exact ⟨mem,⟨checked.extent,checked.members,checked.limit⟩,writable_reopen tab j⟩
  | succ n ih =>
    rw [Layer] at layers ⊢
    exact ⟨layers.1,layers.2.1,layers.2.2.1.reopen_at j,layers.2.2.2.weaken (fun _ layer => ih layer)⟩

def Masks (c : Config) (ids : Finset ℕ) (layout_ : ℕ→Layout) :=
  ∀i∈ids,∀j∈ids,i≠j → ∀p∈(layout_ i).mask (c.page i),p∉(layout_ j).mask (c.page j)

theorem Masks.replace
    (old : Masks c ids layout_)
    (growth_ : Growth c post first)
    (input : Preserves own h)
    (keep : Preserves ((layout_ j).kept (c.page j) h) (a.kept (c.page j) k)) :
    Masks post (inventory c own ids layout_) (Function.update layout_ j a) := by
  have away {i} (hit : i∈inventory c own ids layout_) (mem : j∈ids) (other : i≠j)
      {p} (hp : p∈(layout_ i).mask (c.page i)) : p∉a.mask (c.page j) := by
    obtain ⟨key,_,live⟩ := Finset.mem_filter.mp hit
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (live _ hp)
    exact off (Finmap.mem_of_lookup_eq_some (keep _ _ (((layout_ j).outside _ _
      (old i key j mem other p hp)).trans (input _ _ rd))))
  intro i hi d hd ne p
  obtain ⟨index,active,_⟩ := Finset.mem_filter.mp hi
  obtain ⟨pos,live,_⟩ := Finset.mem_filter.mp hd
  rw [growth_.address _ active,growth_.address _ live]
  by_cases left : i=j
  · subst i
    rw [Function.update_self,Function.update_of_ne ne.symm]
    exact fun hit bad => away hd index ne.symm bad hit
  rw [Function.update_of_ne left]
  by_cases right : d=j
  · subst d
    rw [Function.update_self]
    exact fun hit => away hi pos ne hit
  rw [Function.update_of_ne right]
  exact old _ index _ pos ne _

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
