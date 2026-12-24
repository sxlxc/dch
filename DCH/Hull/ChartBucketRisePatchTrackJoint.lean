module

public import DCH.Hull.ChartBucketRisePatchTrack
import Mathlib.Tactic

/-! Prove preservation of the resident fleet, the incidence registry and its payload for the full in-place ascent. -/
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

theorem Tracks.protected_
    (motion : Tracks c m h k)
    (joint : Joint c.registry c.extra c.pages c.page c.point h db.links m)
    (inside : i∈c.area m) (absent : i∉c.pages) :
    k.lookup i=h.lookup i := by
  rcases motion i inside with eq|⟨⟨j,live,rfl⟩,_⟩
  · exact eq
  exact False.elim (absent (joint.allocated _ live))

theorem Tracks.header
    (motion : Tracks c m h k)
    (joint : Joint c.registry c.extra c.pages c.page c.point h db.links m)
    (member : p∈c.pages) :
    k.lookup (m p).header=h.lookup (m p).header := by
  have inside : (m p).header∈(m p).region p := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  apply motion.protected_ joint (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,member,inside⟩))
  intro bad
  exact Finset.disjoint_left.mp (joint.fleet.apart p member _ bad (joint.fleet.slots _ member).distinct)
    inside (Finset.mem_insert_self ..)

theorem Tracks.registry
    (motion : Tracks c m h k)
    (joint : Joint c.registry c.extra c.pages c.page c.point h db.links m) :
    ∀i∈BucketMemory.Native.storage c.registry,k.lookup i=h.lookup i := by
  intro i hi
  refine motion.protected_ joint (Finset.mem_union_right _ hi) (fun live => ?_)
  exact Finset.disjoint_left.mp joint.apart hi (Finset.mem_biUnion.mpr ⟨_,live,Finset.mem_insert_self ..⟩)

theorem Tracks.joint
    (motion : Tracks c m h k)
    (old : Joint c.registry c.extra c.pages c.page c.point h db.links m) :
    Joint c.registry c.extra c.pages c.page c.point k db.links m := by
  have labels (f r) (hr : r∈c.registry.nodes.live) :=
    motion.registry old _ (BucketMemory.Native.loc_mem c.registry hr f)
  refine ⟨old.registry.mono labels,old.closed,old.labels.mono (labels none),⟨?_,old.fleet.apart⟩,
    old.apart,old.allocated⟩
  intro p hp
  have slot := old.fleet.slots _ hp
  have inside : p∈c.area m :=
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_,hp,Finset.mem_insert_self ..⟩)
  have unchanged (i) (hi : i∈(m p).image.rows) : k.lookup i=h.lookup i := by
    have mem : i∈images c m := Finset.mem_biUnion.mpr ⟨p,hp,hi⟩
    exact motion.protected_ old (images_inside _ _ mem) (fun hit => (images_off old mem hit).1 rfl)
  obtain ⟨head,read,shape⟩ := slot.header
  refine ⟨?_,⟨head,(motion.header old hp).trans read,shape⟩,slot.state.mono unchanged,slot.distinct,
    slot.resident_external,slot.header_external,slot.count⟩
  obtain ⟨v,at_,l,r⟩ := slot.ports
  rcases motion _ inside with eq|⟨_,wire⟩
  · exact ⟨v,eq.trans at_,l,r⟩
  obtain ⟨_,w,_,first_,second_,_,one,two,_⟩ := wire.ports
  obtain rfl := Option.some.inj (at_.symm.trans first_)
  exact ⟨w,second_,one.trans l,two.trans r⟩

theorem Tracks.public_
    (motion : Tracks c m h k) (old : Public c h) : Public c k := by
  intro p hp
  have inside : p∈c.area m :=
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_,hp,Finset.mem_insert_self ..⟩)
  rcases motion _ inside with eq|⟨_,wire⟩
  · rw [eq];exact old _ hp
  obtain ⟨_,w,_,_,hit,ptr,_⟩ := wire.ports
  intro row read x
  obtain rfl := Option.some.inj (read.symm.trans hit)
  simp [ptr]

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
