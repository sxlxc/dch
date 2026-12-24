module

public import DCH.Hull.ChartBucketRisePatchFitZoning
import Mathlib.Tactic

/-! Update ownership and layout assignments, retaining all other pages and their markers through the stack sweep. -/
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

theorem MovedZones.member_old
    (mv : MovedZones c post m own source ids layout_ marks j a)
    (mem : i∈ids) (hit : p∈zone post (Function.update layout_ j a) marks i)
    (live : p∈own.keys) : p∈zone c layout_ marks i := by
  by_cases eq : i=j
  · subst i;exact mv.confined _ hit live
  rw [mv.away mem eq] at hit;exact hit

theorem MovedZones.update
    (mv : MovedZones c post m own source ids layout_ marks j a)
    (descriptor : a.descriptor=(layout_ j).descriptor)
    (ext : Expanded c post m b own k n db)
    (alive : ∀i∈own.keys,i∉((layout_ j).mask (c.page j)).toFinset → i∈k.keys)
    (payload : Preserves source own)
    (sealed_ : Sealed ids layout_ marks k)
    (reserved : Reserved post b k (post.page j) a) :
    Zoning post b k source ids (Function.update layout_ j a) marks := by
  have active (i) (hi : i∈ids) := (ext.growth_.active i).mpr (Or.inr (mv.previous.active _ hi))
  have mark_ : Sealed ids (Function.update layout_ j a) marks k := by
    intro i hi
    by_cases same : i=j
    · subst i;rw [Function.update_self,descriptor];exact sealed_ _ hi
    rw [Function.update_of_ne same];exact sealed_ _ hi
  refine ⟨active,mark_,?_,fun _ hi _ hd ne => mv.apart hi hd ne,?_,?_⟩
  · intro p hp
    obtain ⟨i,mi,hit⟩ := Finset.mem_biUnion.mp hp
    by_cases same : i=j
    · subst i
      rw [zone,Function.update_self] at hit
      exact envelope_live reserved.physical (by rw [descriptor];exact sealed_ j mi) hit
    rw [mv.away mi same] at hit
    exact alive _ (mv.previous.live (one_zone mi hit)) (fun bad =>
      Finset.disjoint_left.mp (mv.previous.split i mi j mv.member same) hit (Finset.mem_insert_of_mem bad))
  · apply Finset.disjoint_left.mpr
    intro p hp bad
    obtain ⟨i,mi,hit⟩ := Finset.mem_biUnion.mp hp
    by_cases same : i=j
    · subst i
      rw [zone,Function.update_self,envelope] at hit
      rcases Finset.mem_insert.mp hit with rfl|key_
      · exact reserved.tip _ (by rw [descriptor];exact sealed_ j mi) bad
      exact Finset.disjoint_left.mp (disjoint_images reserved ext.joint (ext.joint.allocated _ (active j mi)))
        key_ bad
    rw [mv.away mi same] at hit
    exact Finset.disjoint_left.mp mv.previous.secondary (one_zone mi hit) (ext.image bad)
  · apply Finset.disjoint_left.mpr
    intro p hp bad
    obtain ⟨i,mi,hit⟩ := Finset.mem_biUnion.mp hp
    exact Finset.disjoint_left.mp mv.previous.payload
      (one_zone mi (mv.member_old mi hit (Payload.kept payload bad))) bad

theorem MovedZones.exterior
    (mv : MovedZones c post m own source ids layout_ marks j a)
    (hit : p∈outsideZones post (Function.update layout_ j a) marks ids i)
    (live : p∈own.keys) :
    p∈outsideZones c layout_ marks ids i := by
  obtain ⟨d,hd,key_⟩ := Finset.mem_biUnion.mp hit
  exact Finset.mem_biUnion.mpr ⟨d,hd,mv.member_old (Finset.mem_erase.mp hd).2 key_ live⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
