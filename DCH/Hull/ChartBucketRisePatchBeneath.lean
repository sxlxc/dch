module

public import DCH.Hull.ChartBucketRisePatchNext
import Mathlib.Tactic

/-! Protect the caller, dummy and secondary tables in every higher-level sibling read. -/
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

def excluded (c : Config) (m : Fleet) (barrier : Finset ℕ) := images c m ∪ barrier

theorem lower_protected
    (data : Data c m h source fb n height parent a)
    (old : lowerSafe c fb h x height parent remaining)
    (empty : Disjoint h.keys barrier) :
    lowerSafe c fb h x height parent (remaining∪excluded c m barrier) := by
  obtain ⟨_,_,_,_,before_,_,after_⟩ := locate data x (fun _ _ => rfl)
  intro e mem
  have observed : ∃u,Edge c m h fb (c.page parent.1) a u e := by
    rcases List.mem_append.mp mem with left|right
    · exact find_entry before_ left
    · exact find_entry after_ right
  obtain ⟨_,_,tip,_⟩ := observed
  have read := old _ mem
  rw [region,←mask_project] at read
  have held := meet_bound read tip.2
  rw [region,←mask_project]
  apply Carry.to_slot
  apply held.mono
  rw [excluded,←Finset.union_assoc,←mask_union,←mask_union]
  apply NavigationSpliceRepack.projected
  intro i v rd
  have seen := mask_keep _ _ _ _ (mask_keep _ _ _ _ rd)
  exact (lookup_mask _ (Finset.disjoint_left.mp empty (Finmap.mem_of_lookup_eq_some seen))).trans rd

theorem Room.hasSide
    (old : Room h fb c.tag (c.page parent.1) a (namedStore c c.page (height+1) parent))
    (shell : Houses h a f_ pin_ A) : f_.side∈a.history := by
  obtain ⟨f,p,A,_,_,base,side_,_⟩ := old
  have left := shell.face.header
  rw [←shell.header,base.header] at left
  rw [Word.ptr.inj (Carry.field_unique left base.face.header)]
  exact side_

theorem envelope_excludes
    (resident : Reserved c m h p a)
    (mark : marker h a.descriptor=some (.ptr marker_))
    (joint : Joint c.registry c.extra c.pages c.page c.point h db.links m)
    (member : p∈c.pages) (empty : Disjoint h.keys barrier) :
    Disjoint (envelope a p marker_) (excluded c m barrier) := by
  refine Finset.disjoint_union_right.mpr ⟨?_,empty.mono_left (envelope_live resident.physical mark)⟩
  exact Finset.disjoint_insert_left.mpr ⟨resident.tip _ mark,disjoint_images resident joint member⟩

/-- The logical layout of the current ancestor, with a protected working area.
The exclusion of secondary images applies to child references only.
The secondary table of the parent itself remains available for the next call. -/
structure Backed (c : Config) (m : Fleet) (fb : Row) (h : Rows 6)
    (x : Leaf) (height : ℕ) (parent : Tier (height+2)) (a : Layout)
    (f : Shell) (pin_ : Ports) (A : Finset ℕ) (src_ : Item ℕ → Ports → ℕ → Prop)
    (changed_ remaining above barrier : Finset ℕ) : Prop where
  current : Panel c c m fb h c.page x height parent a f pin_ A src_
    changed_ (remaining∪excluded c m barrier) (above∪excluded c m barrier)
  member : f.side∈a.history
  prior : above ⊆ remaining
  covers : envelope a f.page f.mark ⊆ remaining
  clear : Disjoint (envelope a f.page f.mark) (above∪excluded c m barrier)
  references : ∀e∈siblings c x height parent,
    let base := sheltered h changed_ (remaining∪excluded c m barrier)
    Bounds id (Carry.slot base) fb c.tag base e
  images_ : ∀i∈(m f.page).image.rows,i∉above∪barrier

theorem Backed.promote
    (old : Backed c m fb h x height parent a f_ pin_ A src_ changed_ remaining above barrier)
    (keep : Preserves (mask h changed_) k) :
    Backed c m fb k x height parent a f_ pin_ A src_ changed_ remaining above barrier :=
  ⟨old.current.promote keep,old.member,old.prior,old.covers,old.clear,
    fun e hit => Carry.to_slot ((old.references e hit).mono (sheltered_lift keep _)),old.images_⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
