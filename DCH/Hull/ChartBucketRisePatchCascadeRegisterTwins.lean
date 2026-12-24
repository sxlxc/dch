module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterExchange
import Mathlib.Tactic

/-! A split preserves the registry and leaves a vacant, isolated sibling outside every pending frame and all previous admissions. -/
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

theorem Blank.hide
    (old : Blank c m h p hd)
    (lo : p∉A) (hi : hd∉A) :
    Blank c m (mask h A) p hd := by
  refine ⟨⟨?_,old.vacant.free,old.vacant.blank⟩,?_⟩
  · apply ResidentFleet.slot_mono (v:=Enrol.start hd) old.vacant.page
    rw [Enrol.start_region]
    intro i hit
    rcases Finset.mem_insert.mp hit with rfl|hit
    · exact lookup_mask _ lo
    · obtain rfl := Finset.mem_singleton.mp hit
      exact lookup_mask _ hi
  · rw [lookup_mask _ lo]
    exact old.pointer

theorem exchange_twins {α : Type} {addr tk : α→ℕ} {ol nl or_ nr : List ℕ}
    {L R : Sentinels.Symbolic.RecordKeys.Store α} {wl wr : Word}
    (old : Joint post.registry post.extra post.pages post.page post.point h db.links b)
    (pub : Public post h)
    (active : p∈post.pages)
    (private_ : Private post b p a)
    (head : a.header=(b p).header)
    (live : A⊆(a.kept p h).keys)
    (made : Twins addr tk fb tag (a.kept p h) k A p a.descriptor a.header
      other desc hdr (b p).image (b p).history ol nl or_ nr L R wl wr)
    (upperEq : higher k p=higher h p) :
    Exchange post b db h k p a ∧ Blank post b (mask k A) other hdr ∧
      Preserves (a.kept p h) (mask k {other,hdr}) := by
  let rest := spare k other desc hdr or_ nr
  have reduced : Preserves (a.kept p h) rest :=
    fun _ _ rd => spare_kept _ _ _ _ _ _ _ _ (made.keep _ _ rd)
  have use_ : Preserves rest k := spare_kept _ _ _ _ _ _
  have outside : post.area b⊆rest.keys := by
    intro i hi
    by_cases eq : i=p
    · subst i;exact Rise.live made.outside _ (by simp)
    by_cases same : i=a.header
    · subst i;exact Rise.live made.outside _ (by simp)
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (old.live hi)
    exact Finmap.mem_of_lookup_eq_some (reduced _ _ ((a.outside _ _ (private_ _ hi eq same)).trans rd))
  have isolated : ∀i∈rest.keys,i∉({other,hdr} : Finset ℕ) := by
    rw [show rest=spare k other desc hdr or_ nr from rfl,spare_keys]
    intro i hi hit
    exact (Finset.mem_sdiff.mp hi).2 (by simp at hit;rcases hit with rfl|rfl <;> simp)
  have one : other∉post.area b := fun hit => isolated _ (outside hit) (by simp)
  have two : hdr∉post.area b := fun hit => isolated _ (outside hit) (by simp)
  have upper := live.trans (Payload.kept reduced)
  obtain ⟨r,_,_,_,handle,_⟩ := made.lview
  refine ⟨⟨old,pub,active,private_,head,fun _ _ rd => use_ _ _ (reduced _ _ rd),
      base_of_resident made.left.resident,upperEq,r,handle⟩,?_,?_⟩
  · apply Blank.hide (h:=k)
    · refine ⟨⟨base_of_resident made.right.resident,one,two⟩,?_⟩
      obtain ⟨j,_,_,_,⟨_,rd,ptr⟩,_⟩ := made.rview
      obtain ⟨row,read,same⟩ := LeafPage.Numeric.physical rd
      intro v hit
      obtain rfl := Option.some.inj (read.symm.trans hit)
      have pg : row 0=.ptr j := (congrFun same 0).trans ptr
      exact ⟨_,pg⟩
    · exact fun hit => isolated _ (upper hit) (by simp)
    · exact fun hit => isolated _ (upper hit) (by simp)
  · intro i row rd
    have kept := reduced i row rd
    rw [lookup_mask _ (isolated _ (Finmap.mem_of_lookup_eq_some kept))]
    exact use_ _ _ kept


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
