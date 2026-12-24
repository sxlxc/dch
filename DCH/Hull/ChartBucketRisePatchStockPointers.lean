module

public import DCH.Hull.ChartBucketRisePatchStockBottom
import Mathlib.Tactic

/-! The selected page keeps its address and descriptor through a fit, and all other old page pointers survive. -/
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

theorem LivePages.of_archive (archive : Archive c own m epoch (frozen c m own) fb) : LivePages c :=
  archive.index.joint.allocated

theorem pages_outside
    (archive : Archive c own m epoch (frozen c m own) fb)
    (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame) :
    ∀i,c.active i → c.page i∉surround before frame := by
  intro i active
  have joint := archive.index.joint
  obtain ⟨_,read,_⟩ := (joint.fleet.slots _ (joint.allocated _ active)).ports
  exact Finset.disjoint_left.mp (surround_free eq dis) (Finmap.mem_of_lookup_eq_some read)

theorem Begun.pointer
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (made : BottomEdit c post b own epoch fb height nodeX layout_ x mid r u v remaining l)
    (susp : Suspended c v trash stack)
    (archive : Archive c own m epoch (frozen c m own) fb)
    (kept : Preserves (mask own (bottomRange c layout_ (bottom c x height nodeX))) (clean v.heap trash)) :
    Pointers c own (clean v.heap trash) := by
  let z := bottom c x height nodeX
  let a := layout_ z.1
  have base_ := start_.writable
  have joint := archive.index.joint
  intro j active d held
  have current := joint.allocated _ base_.active
  have member := joint.allocated _ active
  by_cases key_ : c.page j=c.page z.1
  · rw [key_] at held ⊢
    rw [Carry.field_unique held (descriptor base_.reserved.physical)]
    obtain ⟨_,same,_⟩ := Fixed.anchor start_ state eq degree_ made.fixed susp
    have seen : c.page z.1∈before.heap.keys := Payload.kept (show Preserves own before.heap by
      rw [eq];exact First.retain _ _) (base_.reserved.physical.live _ List.mem_cons_self)
    have free : c.page z.1∉trash.toFinset := by
      rw [same]
      exact fun hit => (Finset.mem_sdiff.mp hit).2 (Finset.mem_insert_of_mem seen)
    obtain ⟨j,ord,nav,_,_,_,_,one_⟩ := made.made
    obtain ⟨row,rd,field⟩ := one_.made.resident.tip.field
    have read := (exposed (h:=v.heap) (a:=Flat.updated a r epoch j ord nav) rd).2.2
    have found := LeafPage.data read
    have same_ : (Arena.project (F:=4) (clean v.heap trash)).lookup (c.page z.1)=
        (Arena.project v.heap).lookup (c.page z.1) := by
      rw [clean,mask_project,lookup_mask _ free]
    exact ⟨_,same_.trans found,field⟩
  have header : c.page j≠a.header := by
    rw [show a.header=(m (c.page z.1)).header from base_.reserved.physical.header]
    intro head
    exact Finset.disjoint_left.mp (joint.fleet.apart _ member _ current key_) (Finset.mem_insert_self ..)
      (Finset.mem_insert_of_mem (head.symm ▸ Finset.mem_insert_self ..))
  have cell : c.page j∈c.area m := Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨_,member,Finset.mem_insert_self ..⟩)
  have absent : c.page j∉bottomRange c layout_ z := fun hit =>
    base_.reserved.private_ _ cell key_ header (List.mem_toFinset.mp hit)
  obtain ⟨v,read,link⟩ := held
  refine ⟨v,NavigationSpliceRepack.projected kept _ _ ?_,link⟩
  rw [mask_project,lookup_mask _ absent]
  exact read

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
