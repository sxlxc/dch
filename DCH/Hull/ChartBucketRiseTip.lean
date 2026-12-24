module

public import DCH.Hull.ChartBucketRiseLogical
import Mathlib.Tactic

/-! Reuse the split pages as inputs of the new root, on the heap
with the caller and secondary rows removed. -/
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
open PageEditMachine (Kept Ref)
open PagePackMachine (Forest)
open NavigationBuildMachine (Bounds)
open NavigationCommit (core)
variable {α : Type} {addr slot_ : α→ℕ} {tag : Point→ℕ}
    {xx yy : Sentinels.Symbolic.RecordKeys.Item α}

open NavigationPublishSplit (Published work footprint)
open NavigationSpliceRepack (projected hide)
open Incremental.ResidentBase (Image emptyImage)
open Shield (More marker Visible)
open NavigationCommit (higher)
open BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open NavigationChildren (start RowsAt)
open NavigationPublishSplit (Mem Code)


variable {β : Type} {v : Image} {st : Sentinels.Symbolic.RecordKeys.Store α}
  {r d a : ℕ} {count : ℕ}

theorem indexed (pub : Published addr slot_ fb tag h r d a v count ord nav st w)
    (numeric : Shield.Numeric h d A) (safe : r∉A ∧ d∉A)
    (free : ∀i,marker h d=some (.ptr i) → i∉A)
    (parent : β→ℕ) (node : β) (eq : parent node=r) :
    PageCollectMachine.Indexed parent (Arena.project (mask h A)) (.tip (PageResidentMachine.item node st.dir)) := by
  subst r
  intro e mem
  obtain rfl : e=PageResidentMachine.item node st.dir := by simpa [PageCollectMachine.items] using mem
  obtain ⟨_,_,_,_,_,_,bnd,_⟩ := pub.directory
  obtain ⟨p,tag_,rd,link,ref⟩ := bnd.indexed _ List.mem_cons_self
  obtain ⟨q,at_,descriptor⟩ := pub.resident.tip.field
  have qrd := localKept h ord _ _ at_
  obtain rfl := Option.some.inj (rd.symm.trans (LeafPage.data qrd))
  have same : d=tag_ := Word.ptr.inj (descriptor.symm.trans link)
  subst tag_
  obtain ⟨l,u,i,read,lo,hi,tree⟩ := ref.read
  obtain ⟨data,y,z,hit,first,second,lane,last⟩ := numeric
  have match_ := Option.some.inj ((LeafPage.data hit).symm.trans read)
  have lower : y=l := Word.ptr.inj (first.symm.trans (congrFun match_ 0))
  have upper : z=u := Word.ptr.inj (second.symm.trans (congrFun match_ 1))
  have tip : i∉A := free i (by rw [marker,hit,Option.map_some];exact congrArg some (congrFun match_ 2))
  rw [lower] at lane
  rw [upper] at last
  rw [mask_project]
  refine ⟨_,d,(lookup_mask _ safe.1).trans (LeafPage.data qrd),descriptor,_,_,_,
    (lookup_mask _ safe.2).trans read,(lookup_mask _ lane).trans lo,(lookup_mask _ last).trans hi,?_⟩
  cases tree with
  | tip cell => exact .tip ((lookup_mask _ tip).trans cell)

theorem operand (pub : Published addr slot_ fb tag h r d a v count ord nav st w)
    (view : Visible addr slot_ fb tag h r a st A)
    (numeric : Shield.Numeric h d A) (safe : r∉A ∧ d∉A ∧ a∉A)
    (free : ∀i,marker h d=some (.ptr i) → i∉A)
    (parent : β→ℕ) (node : β) (eq : parent node=r) :
    ∃side lo hi,Held (Arena.project (mask h A)) a 3 (.ptr side) ∧
      NavigationSidecar.At addr slot_ fb tag (Arena.project (mask h A)) st side lo hi ∧
      NavigationBuildMachine.Bounds parent (fun _ => lo) fb tag (Arena.project (mask h A))
        (PageResidentMachine.item node st.dir) := by
  obtain ⟨rt,side,lo,hi,_,⟨row,read,ptr⟩,_,data⟩ := view
  obtain ⟨_,_,_,sideRow,_,l,u,_,lv,uv⟩ := data.get
  obtain ⟨q,hit,base,_⟩ := pub.resident.base.ports
  have present := localKept h ord _ _ hit
  have intro_ := indexed pub numeric ⟨safe.1,safe.2.1⟩ free parent node eq
  rw [mask_project] at intro_ ⊢
  have hold : Held (mask (Arena.project h) A) a 3 (.ptr side) :=
    ⟨row,(lookup_mask _ safe.2.2).trans read,ptr⟩
  refine ⟨side,lo,hi,hold,data,intro_,a,side,hi,?_,hold,⟨_,sideRow,rfl⟩,⟨_,sideRow,rfl⟩,l,u,lv,uv⟩
  change Held _ (parent node) _ _
  rw [eq]
  exact ⟨_,(lookup_mask _ safe.1).trans (LeafPage.data present),base⟩

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
