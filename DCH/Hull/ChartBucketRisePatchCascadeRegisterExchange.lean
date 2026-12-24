module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterEnter
public import DCH.Hull.ChartBucketRisePatchFlight
import Mathlib.Tactic

/-! A page replacement may change its own secondary header. All registry rows, other slots and prior owner back-pointers are maintained. -/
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

structure Exchange (post : Config) (b : Fleet) (db : DB) (h k : Rows 6) (p : ℕ) (a : Layout) : Prop where
  old : Joint post.registry post.extra post.pages post.page post.point h db.links b
  pub : Public post h
  active : p∈post.pages
  stored : Private post b p a
  head : a.header=(b p).header
  keep : Preserves (a.kept p h) k
  current : SecondaryHeader.At k p a.header (b p).image (b p).history
  higher_ : higher k p=higher h p
  link : ∃r,Held (Arena.project k) p 0 (.ptr r)

theorem Exchange.same (edit : Exchange post b db h k p a)
    (i) (hi : i∈post.area b) (neq : i≠p) (ne : i≠a.header) :
    k.lookup i=h.lookup i := by
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (edit.old.live hi)
  exact (edit.keep _ _ ((a.outside _ _ (edit.stored _ hi neq ne)).trans rd)).trans rd.symm

theorem Exchange.flight (edit : Exchange post b db h k p a) :
    Flight post b db h k p := by
  have joint := edit.old
  have member := edit.active
  have root_ : (b p).region p⊆ResidentFleet.region post.pages b :=
    fun _ hit => Finset.mem_biUnion.mpr ⟨_,member,hit⟩
  have other (i) (hi : i∈post.pages) (ne : i≠p) (j) (hj : j∈(b i).region i) :
      k.lookup j=h.lookup j := by
    have off := Finset.disjoint_left.mp (joint.fleet.apart _ hi _ member ne) hj
    apply edit.same _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_,hi,hj⟩))
    · exact fun eq => off (eq.symm ▸ Finset.mem_insert_self ..)
    · rw [edit.head];exact fun eq => off (eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have fixed (i) (hi : i∈BucketMemory.Native.storage post.registry) : k.lookup i=h.lookup i := by
    have off := Finset.disjoint_left.mp joint.apart hi
    apply edit.same _ (Finset.mem_union_right _ hi)
    · exact fun eq => off (root_ (eq.symm ▸ Finset.mem_insert_self ..))
    · rw [edit.head];exact fun eq => off (root_ (eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..)))
  have labels (f r) (hr : r∈post.registry.nodes.live) :=
    fixed _ (BucketMemory.Native.loc_mem post.registry hr f)
  refine ⟨⟨joint.registry.mono labels,joint.closed,joint.labels.mono (labels none),
    ⟨?_,joint.fleet.apart⟩,joint.apart,joint.allocated⟩,?_,fixed,
    fun j hj off => other j hj off _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)),?_,?_⟩
  · intro i hi
    by_cases eq : i=p
    · subst i
      rw [←edit.head]
      exact edit.current
    exact ResidentFleet.slot_mono (joint.fleet.slots _ hi) (other _ hi eq)
  · intro i hi
    by_cases eq : i=p
    · subst i
      obtain ⟨r,_,rd,ptr⟩ := edit.link
      obtain ⟨v,hit,same⟩ := LeafPage.Numeric.physical rd
      intro row read x
      obtain rfl := Option.some.inj (hit.symm.trans read)
      have mark : v 0=.ptr r := (congrFun same 0).trans ptr
      simp [mark]
    rw [other _ hi eq _ (Finset.mem_insert_self ..)]
    exact edit.pub _ hi
  · intro i hi
    have safe_ := images_off joint hi member
    exact edit.same _ (images_inside _ _ hi) safe_.1 (fun eq => safe_.2 (eq.trans edit.head))
  · intro i hi
    by_cases eq : i=p
    · subst i;exact edit.higher_
    rw [higher,higher,other _ hi eq _ (Finset.mem_insert_self ..)]


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
