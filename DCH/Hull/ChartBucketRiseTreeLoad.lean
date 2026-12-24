module

public import DCH.Hull.ChartBucketRiseTreeInput
import Mathlib.Tactic

/-! Keep the caller and the temporary search frames out of each rebuild.
The child to edit need not be the root. Other active pages can be
internal storage at arbitrary levels. -/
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

structure Loaded (c post : Config) (epoch : Epoch) (fb : Row) (x : Leaf) (z : Parent)
    (o : Ordering) (a : Layout) (r : Splice) (u : Split.Log.Mem) (b : Fleet)
    (source q frame : Rows 6) : Prop where
  g : Growth c post (epoch.tree.fresh+1)
  active : c.active z.1
  old : Archive post u.heap b (terminal epoch x) q fb
  pub : Public post u.heap
  reserved : Reserved post b u.heap (c.page z.1) a
  prep : Prepared c post epoch fb x z o a r u
  ready : MapAfter c post epoch fb x z o a r (masked a (c.page z.1) u.heap (frame.keys∪images post b))
  wired : List.Forall₂ (Wire post (masked a (c.page z.1) u.heap (frame.keys∪images post b)) fb (flags a r epoch))
    r.descriptors (entries c epoch x z o)
  keys_ : Catalog post source (terminal epoch x) fb
  catalog : Preserves source q
  payload : Preserves source (a.kept (c.page z.1) u.heap)
  frame_ : Intact c z a u.heap q source frame

theorem marker_live (old : Storage h p slot a)
    (hit : Shield.marker h a.descriptor=some (.ptr i)) : i∈h.keys := by
  obtain ⟨row,k,rd,ptr,_,entry⟩ := old.contents.tip.descriptor
  have read := (exposed (a:=a) (h:=h) rd).2.2
  rw [Shield.marker,read,Option.map_some] at hit
  obtain rfl := Word.ptr.inj (ptr.symm.trans (Option.some.inj hit))
  rw [←NavigationSpliceRepack.projectedCore] at entry
  obtain ⟨v,found,_⟩ := LeafPage.Numeric.physical entry
  exact Finmap.mem_of_lookup_eq_some (a.subset _ _ _ _ found)

theorem changeSlot {new : ResidentFleet.Slot} (old : Storage h p slot a)
    (full : SecondaryHeader.At h p new.header new.image new.history)
    (empty_ : new.image=emptyImage) : Storage h p new a := by
  have data := old.contents
  obtain ⟨_,rd,ptr,_⟩ := data.base.ports
  obtain ⟨_,read,target,_⟩ := full.ports
  obtain ⟨op,cp,pr⟩ := exposed (a:=a) (h:=h) rd
  obtain rfl := Option.some.inj (pr.symm.trans read)
  have same := Word.ptr.inj (ptr.symm.trans target)
  rw [←same] at full
  obtain ⟨_,hd,_⟩ := data.base.header
  obtain ⟨oh,ch,_⟩ := exposed (a:=a) (h:=h) hd
  have free : ∀i,i∉new.image.rows := by rw [empty_];exact fun _ => Finset.notMem_empty _
  refine ⟨⟨data.receipt,?_,data.nav,⟨data.external.1,data.external.2.1,fun _ hi => (free _ hi).elim⟩,
    data.tip.field,data.tip.descriptor,data.tip.distinct,data.tip.external.1,data.tip.external.2.1,free _⟩,
    old.spine,old.head,same⟩
  exact NavigationRetirement.base_move full (expose op cp _) (expose oh ch _) (fun _ hi => (free _ hi).elim)

theorem load (old : Writable c m own source fb z a)
    (archive : Archive c own m epoch (frozen c m own) fb)
    (public_ : Public c own) (keys : Preserves source (frozen c m own))
    (labels : Catalog c source epoch fb)
    (eq : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (made : Allocated c epoch fb (frozen c m s.heap) m x (site c x z).entry.data n i o s t post b q')
    (unused : ¬c.active (epoch.tree.fresh+1))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (same_ : u.heap=t.heap) (low : ∀j : Fin 47,j≤2 → u.reg (Fin.castAdd 16 j)=t.reg j) :
    ∃r,Loaded c post epoch fb x z o a r u b source q' frame := by
  have keep : Preserves own s.heap := by rw [eq];exact First.retain _ _
  have more : Preserves own t.heap := fun j row rd => made.before _ _ (keep j row rd)
  have wide := enlarge_writable keep old
  obtain ⟨wideArchive,frozen_⟩ := widen (LeafPage.lift_archive archive keep)
  have prior_ : Preserves source (frozen c m s.heap) := fun j row rd => frozen_ _ _ (keys j row rd)
  obtain ⟨_,_,leaf,_,result⟩ := made.fresh
  have growth : Growth c post (epoch.tree.fresh+1) :=
    ⟨unused,leaf.active,leaf.tag,leaf.address,leaf.heads⟩
  have now : Archive post t.heap b (terminal epoch x) q' fb := by rw [←result];exact leaf.archive
  have pub : Public post t.heap := by
    intro j hj row hit
    rcases leaf.inventory _ hj with ⟨prior,_⟩|⟨_,_,read,nil_⟩
    · obtain ⟨_,rd,_⟩ := (archive.index.joint.fleet.slots _ prior).ports
      obtain rfl := Option.some.inj (hit.symm.trans (more _ _ rd))
      exact public_ _ prior _ rd
    · rw [result] at read
      obtain rfl := Option.some.inj (hit.symm.trans read)
      simp [nil_]
  have sub : images post b⊆images c m := by
    intro j hj
    obtain ⟨p,hp,mem⟩ := Finset.mem_biUnion.mp hj
    rcases leaf.inventory _ hp with ⟨before,eq⟩|⟨empty,_⟩
    · rw [eq] at mem;exact Finset.mem_biUnion.mpr ⟨p,before,mem⟩
    · rw [empty] at mem;exact False.elim (Finset.notMem_empty _ mem)
  have live := (growth.active _).mpr (Or.inr old.active)
  have root_ := now.index.joint.allocated _ live
  rw [growth.address _ old.active] at root_
  have phys : Storage t.heap (c.page z.1) (b (c.page z.1)) a := by
    have present := old.reserved.physical.save more
    rcases leaf.inventory _ root_ with before|⟨empty_,_⟩
    · rw [before.2];exact present
    exact changeSlot present (now.index.joint.fleet.slots _ root_) empty_
  have marker_ (j) (hit : marker t.heap a.descriptor=some (.ptr j)) :
      marker own a.descriptor=some (.ptr j) := by
    obtain ⟨row,rd,_⟩ := old.table.head
    rw [marker,more _ _ rd] at hit
    rw [marker,rd];exact hit
  have res : Reserved post b t.heap (c.page z.1) a :=
    ⟨phys,
      private_added wide.table old.reserved.private_ rfl now leaf.reads,
      fun j hit mem => old.reserved.tip _ (marker_ _ hit) (sub mem)⟩
  have free : ∀j∈source.keys,j∉frame.keys :=
    fun j hj => dis j (Payload.kept archive.reads (Payload.kept keys hj))
  have kept : frame.keys∪images post b⊆s.heap.keys := by
    rw [eq,Finmap.keys_union]
    exact Finset.union_subset Finset.subset_union_right (fun _ hi => Finset.mem_union_left _
      (archive.index.joint.live (images_inside _ _ (sub hi))))
  have source_ : Preserves source (masked a (c.page z.1) s.heap (frame.keys∪images post b)) := by
    intro j row rd
    have outside := Finset.disjoint_left.mp archive.apart (Finmap.mem_of_lookup_eq_some (keys _ _ rd))
    rw [masked,PairPage.mask_lookup,ite_eq_right (fun hj =>
      (Finset.mem_union.mp hj).elim (free _ (Finmap.mem_of_lookup_eq_some rd)) (fun hi => outside (images_inside _ _ (sub hi))))]
    exact wide.table.keys _ _ rd
  have align : Aligned c (masked a (c.page z.1) s.heap (frame.keys∪images c m)) fb z a := by
    rw [←masked_union,masked_frame eq dis];exact old.align
  have alignment := move align (mask_subset (Finset.union_subset_union_right (s:=frame.keys) sub) _)
  obtain ⟨r,prep,ready,_,wired⟩ := order_splice made unused prior_ input wide.table (fun _ => .nil)
    kept alignment source_
  have frame_ : Preserves frame s.heap := by rw [eq];exact First.recover dis
  have intact : Intact c z a t.heap q' source frame := by
    refine ⟨?_,?_,free,fun _ hit => dis _ (marker_live old.reserved.physical (marker_ _ hit))⟩
    · intro j row rd
      have off : j∉c.area m := fun hi => dis j (archive.index.joint.live hi) (Finmap.mem_of_lookup_eq_some rd)
      apply leaf.reads
      rw [frozen,lookup_mask _ off]
      exact frame_ _ _ rd
    · intro j row rd
      have off : j∉a.mask (c.page z.1) := fun hi => dis j (old.table.live _ hi) (Finmap.mem_of_lookup_eq_some rd)
      rw [a.outside _ _ off];exact made.before _ _ (frame_ _ _ rd)
  have marks := catalog_added wideArchive now (First.continuation leaf) made.before labels
  refine ⟨r,growth,old.active,by rw [same_];exact now,by rw [same_];exact pub,by rw [same_];exact res,
    ?_,by rw [same_];exact ready,by rw [same_];exact wired,marks,
    fun _ _ rd => leaf.reads _ _ (prior_ _ _ rd),by rw [same_];exact fun _ _ rd => a.mono _ more _ _ (old.table.keys _ _ rd),by rw [same_];exact intact⟩
  cases u with
  | mk regs heap =>
    dsimp only at same_
    subst heap
    exact ⟨prep.children,prep.budget,prep.resident,prep.spine,prep.head,prep.prior,prep.length,
      (low 0 (by decide)).trans prep.cursor,(low 1 (by decide)).trans prep.first,
      (low 2 (by decide)).trans prep.second,prep.low,prep.high,prep.wired⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
