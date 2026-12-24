module

public import DCH.Hull.ChartBucketFitRestrict
public import DCH.Hull.ChartBucketFirstFrame
import Mathlib.Tactic

/-! Start a framed splice using only the local editable representation
and the supplied caller frame. Keep both the previous image set and
the caller records out of every descriptor and terminal. -/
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


theorem masked_frame (eq : h=own ∪ frame) (dis : own.Disjoint frame) :
    mask h frame.keys=own := by
  apply Finmap.ext_lookup
  intro j
  rw [eq,mask_lookup]
  split
  · rename_i hit
    exact (Finmap.lookup_eq_none.mpr (fun hi => dis _ hi hit)).symm
  · exact Finmap.lookup_union_left_of_not_in ‹j∉frame.keys›

theorem extracted (keep : Preserves frame h) :
    h=mask h frame.keys ∪ frame ∧ (mask h frame.keys).Disjoint frame := by
  obtain ⟨after,eq,dis⟩ := First.extract keep
  rw [masked_frame eq dis]
  exact ⟨eq,dis⟩

theorem Ready.tip_live (old : Ready c m h epoch fb source z a w)
    (hit : Shield.marker h a.descriptor=some (.ptr i)) : i∈h.keys := by
  obtain ⟨row,k,rd,ptr,_,entry⟩ := old.contents.tip.descriptor
  have read := (exposed (a:=a) (h:=h) rd).2.2
  rw [Shield.marker,read,Option.map_some] at hit
  obtain rfl := Word.ptr.inj (ptr.symm.trans (Option.some.inj hit))
  rw [←NavigationSpliceRepack.projectedCore] at entry
  obtain ⟨v,found,_⟩ := LeafPage.Numeric.physical entry
  exact Finmap.mem_of_lookup_eq_some (a.subset _ _ _ _ found)

theorem Ready.local_keys (old : Ready c m own epoch fb source z a w) (dis : own.Disjoint frame) :
    ∀j∈source.keys,j∉frame.keys := by
  intro j hj
  exact dis j (Payload.kept old.archive.reads (Payload.kept old.payload hj))

theorem Ready.external_frame (old : Ready c m own epoch fb source z a w)
    (eq : h=own ∪ frame) (dis : own.Disjoint frame) :
    Preserves frame (frozen c m h) ∧ Preserves frame (a.kept (c.page z.1) h) := by
  subst h
  constructor
  · intro j row rd
    have off : j∉c.area m := fun hi => dis j (old.archive.index.joint.live hi) (Finmap.mem_of_lookup_eq_some rd)
    rw [frozen,lookup_mask _ off]
    exact First.recover dis _ _ rd
  · intro j row rd
    have off : j∉a.mask (c.page z.1) := fun hi => dis j (old.tab.live _ hi) (Finmap.mem_of_lookup_eq_some rd)
    rw [a.outside _ _ off]
    exact First.recover dis _ _ rd

structure Intact (c : Config) (z : Parent) (a : Layout) (h q source frame : Rows 6) : Prop where
  archive : Preserves frame q
  kept : Preserves frame (a.kept (c.page z.1) h)
  free : ∀i∈source.keys,i∉frame.keys
  tip : ∀i,Shield.marker h a.descriptor=some (.ptr i) → i∉frame.keys

theorem stage_framed (eq : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Ready c m own epoch fb source z a w)
    (made : Allocated c epoch fb (frozen c m s.heap) m x (site c x z).entry.data n i o s t post b q')
    (unused : ¬c.active (epoch.tree.fresh+1))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x))) (extra : Fin 16→Word) :
    ∃r,Stage c post epoch fb x z o a r (t.extend extra) b source q' ∧
      Protected c post epoch fb x z o a r (t.extend extra) b frame.keys ∧
      Intact c z a t.heap q' source frame := by
  have wide := old.attach (h:=own) (k:=s.heap) (by rw [eq];exact First.retain _ _)
  have live : frame.keys⊆s.heap.keys := by rw [eq,Finmap.keys_union];exact Finset.subset_union_right
  have preserve := old.external_frame eq dis
  have local_ := masked_frame eq dis
  obtain ⟨r,st,shield⟩ := stageWith wide made unused input extra live (old.local_keys dis)
    (by rw [←masked_union,local_];exact old.align) (by rw [←masked_union,local_];exact old.term)
  obtain ⟨_,_,leaf,_⟩ := made.fresh
  refine ⟨r,st,shield,fun _ _ rd => leaf.reads _ _ (preserve.1 _ _ rd),
    fun _ _ rd => a.mono _ made.before _ _ (preserve.2 _ _ rd),old.local_keys dis,?_⟩
  intro i hit
  obtain ⟨row,rd,_⟩ := old.tab.head
  have keep : Preserves own t.heap := by
    intro i row ri
    apply made.before
    rw [eq];exact First.retain _ _ _ _ ri
  apply dis i
  apply old.tip_live
  rw [Shield.marker,keep _ _ rd] at hit
  rw [Shield.marker,rd];exact hit


end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
