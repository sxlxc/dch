module

public import DCH.Hull.ChartBucketRiseRegister
import Mathlib.Tactic

/-! Registering a sibling and its parent extends the page map. An old
directory is insensitive to the new addresses outside its children. -/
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


variable {dst : α→ℕ} {heap : Rows 4} {page : Sentinels.Symbolic.RecordKeys.Page α}
    {st : Sentinels.Symbolic.RecordKeys.Store α}
open PageCollectMachine (items)
open BTree.Addressed.DirectoryMachine (Stored)

theorem ordinary_names
    (same : ∀e∈PageCollectMachine.items page,dst e.data=addr e.data)
    (read : Stored (fun e => addr e.data) heap (directory page) i) :
    Stored (fun e => dst e.data) heap (directory page) i := by
  induction page generalizing i with
  | tip x =>
    cases read with
    | tip cell =>
      constructor
      simpa only [same x List.mem_cons_self] using cell
  | fork lo hi a b l r il ir =>
    cases read with
    | fork q value cell left right =>
      exact .fork q value cell (il (fun e mem => same e (List.mem_append_left _ mem)) left)
        (ir (fun e mem => same e (List.mem_append_right _ mem)) right)

theorem ref_names (same : ∀e∈PageCollectMachine.items page,dst e.data=addr e.data)
    (ref : Ref addr heap page i) : Ref dst heap page i := by
  obtain ⟨lo,hi,root,rd,low,high,stored⟩ := ref.read
  exact ⟨lo,hi,root,rd,low,high,ordinary_names same stored⟩

theorem seek_names (same : ∀e∈PageCollectMachine.items page,dst e.data=addr e.data)
    (stored : PageSeekMachine.Stored addr slot_ fb tag heap page i d w) :
    PageSeekMachine.Stored dst slot_ fb tag heap page i d w := by
  induction stored with
  | @tip e i d rd raw valid ref =>
    exact .tip (by rw [same e List.mem_cons_self];exact rd) raw valid (ref_names same ref)
  | fork cut valid read ref _ _ il ir =>
    exact .fork cut valid read (ref_names same ref)
      (il (fun e mem => same e (List.mem_append_left _ mem)))
      (ir (fun e mem => same e (List.mem_append_right _ mem)))

theorem side_names (same : ∀e∈PageCollectMachine.items st.dir,dst e.data=addr e.data)
    (view : NavigationSidecar.At addr slot_ fb tag heap st side left_ right_) :
    NavigationSidecar.At dst slot_ fb tag heap st side left_ right_ := by
  obtain ⟨nav,p,key,lk,stored,rest⟩ := view.get
  exact ⟨nav,p,key,lk,seek_names same stored,rest⟩

theorem visible_names {r a : ℕ} (same : ∀e∈PageCollectMachine.items st.dir,dst e.data=addr e.data)
    (vis : Visible addr slot_ fb tag h r a st A) :
    Visible dst slot_ fb tag h r a st A := by
  obtain ⟨rt,s,l,u,first,second,directory_,index⟩ := vis
  exact ⟨rt,s,l,u,first,second,ordinary_names same directory_,side_names same index⟩

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
