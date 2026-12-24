module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterScope
public import DCH.Hull.ChartBucketRisePatchCascadeRegisterDouble
public import DCH.Hull.ChartBucketRisePatchCascadeRegisterSingle
import Mathlib.Tactic

/-! A registry sweep returns both physical log ports, the complete secondary directory, and frame preservation. -/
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

variable {hasRoot : Bool}

abbrev logs (c : Config) (epoch : Epoch) (x : Leaf) (height : ℕ) (t : Tier (height+1)) :=
  (growth c x epoch.tree.fresh epoch.tree.fresh (height+1) t).events

structure Filed (c post P : Config) (m b b' : Fleet) (epoch : Epoch) (fb : Row) (x : Leaf) (height : ℕ)
    (nodeX : Tier (height+1)) (u dst : Split.Log.Mem) (frame source after : Rows 6) (page : ℕ→ℕ) (hasRoot : Bool) : Prop where
  staged : Enterable c post m b epoch fb x height nodeX u frame source after page (dst.reg 58) hasRoot
  registry : Admissions epoch page post b u.heap (jobs epoch.tree.fresh hasRoot (logs c epoch x height nodeX)) P b' dst.heap
  address : dst.reg 45=u.reg 45
  same : dst.reg 57=u.reg 57
  frame_ : Preserves frame (frozen P b' dst.heap)
  stored : Detached P (mask dst.heap frame.keys) b' epoch
  public_ : Public P (mask dst.heap frame.keys)
  linked : ∀i,i∈epoch.tree.root.nodes ∨ i∈jobs epoch.tree.fresh hasRoot (logs c epoch x height nodeX) →
    LinkedHead P (mask dst.heap frame.keys) i
  raw : Raw P.page P.tag (frozen P b' (mask dst.heap frame.keys)) fb (dst.reg 57) (dst.reg 58)
    (logs c epoch x height nodeX)

theorem file
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (old : Archive c own m epoch (frozen c m own) fb)
    (st_ : Origin c post m b own epoch)
    (ready : Enterable c post m b epoch fb x height nodeX u frame source after page (dst.reg 58) hasRoot)
    (add : Admissions epoch page post b u.heap (jobs epoch.tree.fresh hasRoot (logs c epoch x height nodeX)) P b' dst.heap)
    (addr : dst.reg 45=u.reg 45) (same : dst.reg 57=u.reg 57) :
    Filed c post P m b b' epoch fb x height nodeX u dst frame source after page hasRoot := by
  obtain ⟨det,pub⟩ := add.valid ready.desk.valid ready.desk.public_
  have slots := ready.slots_
  rw [mask_union] at slots
  have held := add.keep slots (Finset.subset_union_left.trans Finset.subset_union_left) ready.frame_
  obtain ⟨traced,current,final_⟩ := installed det pub held
  have small := Payload.kept held
  rw [frozen,mask_keys] at small
  have linked (i) (hit : i∈epoch.tree.root.nodes ∨ i∈jobs epoch.tree.fresh hasRoot (logs c epoch x height nodeX)) :
      LinkedHead P (mask dst.heap frame.keys) i := by
    obtain ⟨active,row,read,ptr⟩ := add.link (hit.symm.imp_right (ready.desk.linked _))
    have inside : P.page i∈P.area b' := Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨_,det.joint.allocated _ active,Finset.mem_insert_self ..⟩)
    have off : P.page i∉frame.keys := fun hit => (Finset.mem_sdiff.mp (small hit)).2 inside
    exact ⟨active,row,(lookup_mask _ off).trans read,ptr⟩
  refine ⟨ready,add,addr,same,held,current,final_,linked,?_⟩
  apply raw_frozen current.joint final_
  · rw [same,add.same_tag,st_.growth_.tag,mask_union]
    have less : images P b'⊆images c m := by rw [add.images_];exact st_.image
    have kept := mask_subset (Finset.union_subset_union (Finset.Subset.refl frame.keys) less) dst.heap
    apply ((ready.old.raw.project (add.project _)).mono kept).remap
    intro e mem j hj
    rcases ready.outcome.cover state mem hj with requested|existing
    · exact add.address _ requested
    have live := old.index.routing.active j existing
    have prior := (st_.growth_.active _).mpr (Or.inr live)
    exact (add.previous _ prior).trans ((st_.growth_.address _ live).trans
      (ready.old.agree _ (state.limit j live)).symm)
  · exact fun _ hit _ mem => (linked _ (ready.outcome.cover state hit mem).symm).1

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
