module

public import DCH.Hull.ChartBucketRiseFork
public import DCH.Hull.ChartBucketCarryTip
import Mathlib.Tactic

/-! Expose the child’s current descriptor together with both key bounds.
The parent editor can consume this reference at any height, using
the child’s resident address as the entry payload. -/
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


open NavigationBuildMachine (Bounds)
open Carry (Tip)
open PageResidentMachine (item)

theorem convert {tag : Point→ℕ} {heap : Rows 4}
    (old : Bounds id_ (fun _ => j) fb tag heap (entry node)) :
    Bounds id (fun _ => j) fb tag heap (item (id_ node) node.2.dir) := by
  refine ⟨?_,old.get⟩
  intro e mem
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨row,idx,rd,ptr,ref⟩ := old.indexed _ List.mem_cons_self
  obtain ⟨lo,hi,i,read,low,high,stored⟩ := ref.read
  refine ⟨row,idx,rd,ptr,lo,hi,i,read,low,high,?_⟩
  cases stored with
  | tip cell => exact .tip cell

theorem from_bound {base : ℕ} {tag : Point→ℕ}
    (old : Bounds id_ (fun _ => j) fb tag (Arena.project k) (entry node))
    (same : id_ node=base) (phys : Storage h base slot a) (keep : Preserves k h) :
    Tip fb tag (Arena.project k) a.descriptor (item base node.2.dir) := by
  have bound := convert old
  rw [same] at bound
  obtain ⟨row,idx,rd,ptr,ref⟩ := bound.indexed _ List.mem_cons_self
  obtain ⟨v,hit,key⟩ := phys.contents.tip.field
  have page := (exposed (a:=a) (h:=h) hit).2.2
  have data := NavigationSpliceRepack.projected keep _ _ rd
  have named : idx=a.descriptor := Word.ptr.inj (Carry.field_unique
    ⟨_,data,ptr⟩ ⟨_,LeafPage.data page,key⟩)
  subst idx
  exact ⟨ref,Carry.to_slot bound⟩

theorem under {keys : ℕ→ℕ} {tag : Point→ℕ}
    (made : Fork c post m b h q k epoch i p d hd id_ pick node other fb tag cs ord nav A) :
    Preserves h ((rootLayout d hd ord nav cs keys).kept p k) := by
  intro j row rd
  rw [Layout.outside _ _ _ (apart made keys _ (Finmap.mem_of_lookup_eq_some rd))]
  exact made.save _ _ rd


theorem descriptor (phys : Storage h p slot a) :
    Held (Arena.project h) p 3 (.ptr a.descriptor) := by
  obtain ⟨row,rd,ptr⟩ := phys.contents.tip.field
  exact ⟨_,LeafPage.data (exposed (a:=a) (h:=h) rd).2.2,ptr⟩

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
