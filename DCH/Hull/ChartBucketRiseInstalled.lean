module

public import DCH.Hull.ChartBucketRiseDirectory
import Mathlib.Tactic

/-! Keep both split and registration evidence together. Every protected
read still works on the final heap outside the caller rows, even after
a nonempty secondary image was kept on the original page. -/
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


structure Installed (c post P : Config) (epoch : Epoch) (fb : Row) (x : Leaf) (z : Parent)
    (o : Ordering) (a : Layout) (r : Splice) (u v dst : Split.Log.Mem) (b b' : Fleet)
    (source q frame : Rows 6) (l k' : Side) (j p d hd : ℕ) (ord nav ord' nav' : List ℕ) (names : Names) :
    Prop where
  st : Stage c post epoch fb x z o a r u b source q
  guarded : Protected c post epoch fb x z o a r u b frame.keys
  intact : Intact c z a u.heap q source frame
  made : Divided c post epoch fb x z o a r u v (b (c.page z.1)) (frame.keys∪images post b)
    l k' j p d hd ord nav ord' nav'
  ln : Linked post P b b' v dst epoch z l k' p a.header hd (flags a r epoch) fb
    (frame.keys∪images post b) names


variable {names : Names}

namespace Installed
variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)
include all_


theorem inside : frame.keys∪images post b⊆(a.kept (c.page z.1) u.heap).keys := by
  have st := all_.st
  have mem := st.old.index.joint.allocated _ ((st.g.active _).mpr (Or.inr st.active))
  rw [st.g.address _ st.active] at mem
  exact Finset.union_subset (Payload.kept all_.intact.kept)
    (images_kept st.old.index.joint mem st.header st.safe)

theorem excludes : p∉(a.kept (c.page z.1) u.heap).keys ∧ hd∉(a.kept (c.page z.1) u.heap).keys := by
  have sep := Payload.kept all_.made.keep
  rw [spare_keys] at sep
  exact ⟨fun h => (Finset.mem_sdiff.mp (sep h)).2 (by simp),
    fun h => (Finset.mem_sdiff.mp (sep h)).2 (by simp)⟩

theorem previous : Preserves (a.kept (c.page z.1) u.heap) dst.heap :=
  all_.ln.saved all_.made.full all_.excludes.1

theorem view : Preserves (masked a (c.page z.1) u.heap (frame.keys∪images post b))
    (mask dst.heap (frame.keys∪images post b)) :=
  NavigationSpliceRepack.hide all_.previous _

theorem keep (read : Preserves h q) (prior : Preserves h (a.kept (c.page z.1) u.heap)) :
    Preserves h (frozen P b' dst.heap) := by
  apply all_.ln.keep _ (fun hit => all_.excludes.1 (Payload.kept prior hit))
    (fun hit => all_.excludes.2 (Payload.kept prior hit))
  intro i row rd
  have off := Finset.disjoint_left.mp all_.st.old.apart (Finmap.mem_of_lookup_eq_some (read _ _ rd))
  rw [frozen,lookup_mask _ off]
  exact all_.made.full _ _ (prior _ _ rd)

theorem frame_ : Preserves frame (frozen P b' dst.heap) :=
  all_.keep all_.intact.archive all_.intact.kept

theorem caller : Preserves frame dst.heap :=
  fun _ _ rd => all_.previous _ _ (all_.intact.kept _ _ rd)

theorem area (i) (hit : i∈P.area b') : i∉frame.keys := by
  intro mem
  have loc := Payload.kept all_.frame_ mem
  rw [frozen,mask_keys] at loc
  exact (Finset.mem_sdiff.mp loc).2 hit

theorem payload : Preserves source (frozen P b' (mask dst.heap frame.keys)) := by
  intro i row rd
  have free := all_.intact.free _ (Finmap.mem_of_lookup_eq_some rd)
  have full := all_.keep all_.st.catalog all_.st.payload _ _ rd
  rw [frozen,mask_lookup] at full ⊢
  rw [lookup_mask _ free]
  exact full

theorem public_ : Public P (mask dst.heap frame.keys) := by
  have full : Public P dst.heap := by
    apply all_.ln.public_ (all_.made.public_ all_.st)
    obtain ⟨_,_,_,_,⟨_,rd,ptr⟩,_⟩ := all_.made.twins.rview
    intro row hit x
    obtain rfl := Option.some.inj (rd.symm.trans (LeafPage.data hit))
    have code : row 0=.ptr _ := ptr
    simp [code]
  exact fun i hi row rd => full i hi row (mask_keep _ _ _ _ rd)

theorem detached : Detached P (mask dst.heap frame.keys) b' epoch := by
  have full := all_.ln.detached
  have stay := full.joint.mono (fun _ hit => lookup_mask _ (all_.area _ hit))
  obtain ⟨_,_,aligned,valid,distinct,limit⟩ := full
  exact ⟨⟨⟨∅,rfl,fun _ _ rd => by simp at rd,by simp⟩,by simp [detach,Sentinels.Symbolic.Root.nodes]⟩,
    stay,aligned,valid,distinct,limit⟩

theorem back : Back post v.heap z.1 := by
  have st := all_.st
  obtain ⟨w,old,hi⟩ := st.back
  obtain ⟨row,_,now,_⟩ := all_.made.page
  have high := all_.made.higher_
  simp only [higher,old,now,Option.map_some,Option.some.injEq] at high
  have arg : row 4=w 4 := congrFun high 0
  unfold Back
  rw [st.g.address _ st.active]
  exact ⟨row,now,arg.trans hi⟩

theorem retained : Retained post u.heap dst.heap := by
  have st := all_.st
  have member := st.old.index.joint.allocated _ ((st.g.active _).mpr (Or.inr st.active))
  rw [st.g.address _ st.active] at member
  have main : (b (c.page z.1)).region (c.page z.1)⊆ResidentFleet.region post.pages b :=
    fun _ h => Finset.mem_biUnion.mpr ⟨_,member,h⟩
  have page := main (Finset.mem_insert_self ..)
  have header : a.header∈ResidentFleet.region post.pages b := by
    rw [st.header]
    exact main (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  intro i hi
  have mem : post.registry.nodes.address (.line i)∈BucketMemory.Native.storage post.registry :=
    BucketMemory.Native.loc_mem post.registry hi none
  have sep := Finset.disjoint_left.mp st.old.index.joint.apart mem
  exact (all_.ln.retained _ hi).trans (all_.made.unchanged st _ (Finset.mem_union_right _ mem)
    (fun eq => sep (eq.symm ▸ page)) (fun eq => sep (eq.symm ▸ header)))

end Installed
end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
