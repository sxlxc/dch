module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterPreserve
import Mathlib.Tactic

/-! A physical split record cannot alias a resident, secondary header, or registry row. -/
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


variable {st : Entries} {site_ : Carry.Focus} {low high : Element} {ls rs : List Cell}
  {cell : Cell} {depth : ℕ}
variable {lo hi : ℕ} {sl sr : Entries} {other desc hdr : ℕ}

open Split.Log (Raw Region)
variable {ev : Sentinels.Symbolic.Event} {events : List Sentinels.Symbolic.Event}
    {tag : Point→ℕ}

variable {requested : List ℕ} {new_ : ℕ→ℕ} {hd₂ : ℕ}

theorem record_exterior
    (joint : Joint c.registry c.extra c.pages c.page c.point h db.links m)
    (off : i∉images c m)
    (read : h.lookup i=some w')
    (left : w' 0=.ptr p) (right : w' 1=.ptr j)
    (lo : p∈c.pages) (hi : j∈c.pages) : i∉c.area m := by
  intro hit
  rcases Finset.mem_union.mp hit with region_|reg_
  · obtain ⟨r,member,part⟩ := Finset.mem_biUnion.mp region_
    have base := joint.fleet.slots _ member
    rcases Finset.mem_insert.mp part with rfl|part
    · obtain ⟨v,rd,ptr,_⟩ := base.ports
      obtain rfl := Option.some.inj (read.symm.trans rd)
      obtain rfl := Word.ptr.inj (right.symm.trans ptr)
      by_cases eq : i=(m i).header
      · exact base.distinct eq
      exact Finset.disjoint_left.mp (joint.fleet.apart _ member _ hi eq)
        (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)) (Finset.mem_insert_self ..)
    rcases Finset.mem_insert.mp part with rfl|img
    · obtain ⟨v,rd,root_,_⟩ := base.header
      obtain rfl := Option.some.inj (read.symm.trans rd)
      have mem : p∈images c m := Finset.mem_biUnion.mpr
        ⟨r,member,Flat.target base.state (root_.symm.trans left)⟩
      exact (images_off joint mem lo).1 rfl
    exact off (Finset.mem_biUnion.mpr ⟨r,member,img⟩)
  have avoids : p∉BucketMemory.Native.storage c.registry :=
    Finset.disjoint_right.mp joint.apart (Finset.mem_biUnion.mpr ⟨p,lo,Finset.mem_insert_self ..⟩)
  apply avoids
  obtain ⟨lane,r,hr,rfl⟩ := (Enrol.storage_iff _ _).mp reg_
  cases lane with
  | none =>
    obtain ⟨v,rd,slots⟩ := joint.registry.descriptors r hr
    obtain rfl := Option.some.inj (read.symm.trans rd)
    rw [Word.ptr.inj (left.symm.trans (slots .actual))]
    exact BucketMemory.Native.loc_mem _ hr (some .actual)
  | some lane =>
    obtain rfl := Option.some.inj (read.symm.trans (joint.registry.lanes lane r hr))
    have live := (joint.closed lane).1.sends _ hr
    rw [Word.ptr.inj left.symm]
    exact BucketMemory.Native.loc_mem _ live (some lane)

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
