module

public import DCH.Hull.ChartBucketRisePatchFitShieldLocal
import Mathlib.Tactic

/-! The old identifiers and marker addresses are reusable. Repacking only consumes fresh cells or cells released by that same page. -/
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

theorem Zoning.inventory_eq (design : Zoning c m own source ids layout_ marks) :
    inventory c own ids layout_=ids := by
  ext i
  exact ⟨fun hi => (Finset.mem_filter.mp hi).1,fun hi => Finset.mem_filter.mpr
    ⟨hi,design.active _ hi,fun _ hit =>
      design.live (one_zone hi (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hit)))⟩⟩

theorem Ascended.alive
    (made : Ascended c post m b own epoch fb height nodeX yT layout_ x before mid r u dst remaining)
    (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame)
    (mem : i∈own.keys)
    (outside : i∉bottomRange c layout_ (bottom c x height nodeX)) :
    i∈(mask dst.heap frame.keys).keys := by
  obtain ⟨_,_,_,_,_,_,_,saved,_,result⟩ := made.trace
  have free := Finset.disjoint_left.mp (surround_free eq dis) mem
  simp only [surround,Finset.mem_insert,not_or] at free
  have live := Payload.kept saved (show i∈(mask own (bottomRange c layout_ (bottom c x height nodeX))).keys by
    rw [mask_keys];exact Finset.mem_sdiff.mpr ⟨mem,outside⟩)
  rw [mask_keys,result.effect.shape]
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp live
  exact Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some
    ((Finmap.lookup_erase_ne free.1).trans rd),free.2⟩

structure MovedZones (c post : Config) (m : Fleet) (own source : Rows 6) (ids : Finset ℕ)
    (layout_ : ℕ→Layout) (marks : ℕ→ℕ) (j : ℕ) (a : Layout) : Prop where
  previous : Zoning c m own source ids layout_ marks
  member : j∈ids
  addr : ∀i∈ids,post.page i=c.page i
  confined : ∀i∈zone post (Function.update layout_ j a) marks j,i∈own.keys → i∈zone c layout_ marks j

theorem MovedZones.of_keep
    (design : Zoning c m own source ids layout_ marks)
    (mem : j∈ids)
    (grow_ : Growth c post n)
    (old : Preserves own h)
    (keep : Preserves ((layout_ j).kept (c.page j) h) (a.kept (c.page j) k)) :
    MovedZones c post m own source ids layout_ marks j a := by
  refine ⟨design,mem,fun _ hit => grow_.address _ (design.active _ hit),?_⟩
  intro i hi live
  rw [zone,Function.update_self,grow_.address _ (design.active _ mem)] at hi
  rcases Finset.mem_insert.mp hi with rfl|hit
  · exact Finset.mem_insert_self ..
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp live
  apply Finset.mem_insert_of_mem
  by_contra bad
  have free := List.mem_toFinset.not.mp bad
  have previous := ((layout_ j).outside (c.page j) h free).trans (old _ _ rd)
  exact off (Finmap.mem_of_lookup_eq_some (keep _ _ previous)) (List.mem_toFinset.mp hit)

theorem MovedZones.away
    (mv : MovedZones c post m own source ids layout_ marks j a)
    (mi : i∈ids) (ne : i≠j) :
    zone post (Function.update layout_ j a) marks i=zone c layout_ marks i := by
  rw [zone,zone,Function.update_of_ne ne,mv.addr _ mi]

theorem MovedZones.apart
    (mv : MovedZones c post m own source ids layout_ marks j a)
    (mi : i∈ids) (md : d∈ids) (ne : i≠d) :
    Disjoint (zone post (Function.update layout_ j a) marks i)
      (zone post (Function.update layout_ j a) marks d) := by
  have first_ {k} (mk : k∈ids) (diff : k≠j) :
      Disjoint (zone post (Function.update layout_ j a) marks j) (zone c layout_ marks k) :=
    Finset.disjoint_left.mpr (fun p hp hit =>
      Finset.disjoint_left.mp (mv.previous.split _ mv.member _ mk diff.symm)
        (mv.confined p hp (mv.previous.live (one_zone mk hit))) hit)
  by_cases eq : i=j
  · subst i;rw [mv.away md ne.symm];exact first_ md ne.symm
  rw [mv.away mi eq]
  by_cases ed : d=j
  · subst d;exact (first_ mi eq).symm
  rw [mv.away md ed];exact mv.previous.split _ mi _ md ne

theorem MovedZones.protected
    (mv : MovedZones c post m own source ids layout_ marks j a) :
    outsideZones post (Function.update layout_ j a) marks ids j=outsideZones c layout_ marks ids j := by
  unfold outsideZones zoneSet
  exact Finset.biUnion_congr rfl (fun i hi =>
    mv.away (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1)

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
