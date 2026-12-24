module

public import DCH.Hull.ChartBucketRisePatchTrioKeep
import Mathlib.Tactic

/-! Combine the independently retained child view, aligned leaves, and true ownership region into a reusable tip. -/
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

variable {ids : Finset ℕ} {layout_ : ℕ→Layout} {marks : ℕ→ℕ}
    {left right : Parent} {mk ml mr : ℕ}

variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)

variable {peer : ℕ} {top : Finset ℕ} {t_ : Parent}
open NavigationRepack (Resident)
open Incremental.ResidentBase (Image)
variable {image : Image}

include all_
theorem one_protected
    (design : Zoning P b' (mask dst.heap frame.keys) source ids layout_ marks)
    (member : t_.1∈ids) (address : layout_ t_.1=L)
    (outside : outsideZones P layout_ marks ids t_.1=top∪envelope R peer mr)
    (fresh : ∀i∈v.heap.keys,i∉top)
    (prior : Preserves (a.kept (c.page z.1) u.heap) (L.kept (P.page t_.1) v.heap))
    (adjacent : Preserves (a.kept (c.page z.1) u.heap) (R.kept peer v.heap))
    (phys : Storage (mask dst.heap frame.keys) peer slot R)
    (ptr : marker (mask dst.heap frame.keys) R.descriptor=some (.ptr mr))
    (rep : Resident v.heap peer R.descriptor R.header image n R.ordinary R.history)
    (other : P.page t_.1≠peer)
    (ready : Writable P b' (mask dst.heap frame.keys) source fb t_ L)
    (links : Back P (mask dst.heap frame.keys) t_.1)
    (rows : List.Forall₂ (Located post (masked a (c.page z.1) u.heap (frame.keys∪images post b))
      fb L.slot) L.children (PageCollectMachine.items (store post t_).dir))
    (flags_ : ∀y : Child,flags a r epoch (PairPage.item post y).data=L.slot y.1)
    (proof_ : Screened (Locate.addr post 0) (flags a r epoch) fb post.tag v.heap
      ((frame.keys∪images post b)∪(cells R.children).toFinset) peer R.descriptor
      (P.page t_.1) (store post t_)) :
    LocalBottom P b' (mask (mask dst.heap frame.keys) (outsideZones P layout_ marks ids t_.1)) source fb t_ L := by
  let h := mask dst.heap frame.keys
  let A := outsideZones P layout_ marks ids t_.1
  let k := mask h A
  have joint := all_.detached.joint
  have ln := all_.ln
  have clear (e) (mem : e∈PageCollectMachine.items (store post t_).dir) :
      Locate.addr post 0 e.data≠peer := by
    obtain ⟨_,_,y,rfl,seat,_⟩ := aligned rows mem
    exact avoid_peer adjacent seat
  have visible : Screen (Locate.addr post 0) (flags a r epoch) fb post.tag
      (Arena.project (mask k (images P b'))) (P.page t_.1) (store post t_) := by
    dsimp only [k,h,A]
    rw [outside]
    exact through_marker (proof_.transfer ln fresh rep) phys ptr other clear
  have matched : List.Forall₂ (Located post (masked L (P.page t_.1) k (images P b')) fb L.slot)
      L.children (PageCollectMachine.items (store post t_).dir) := by
    dsimp only [k,h,A]
    rw [outside]
    exact (paired_keep all_ prior adjacent fresh phys ptr).aligned rows (fun _ _ seat => avoid_peer adjacent seat)
  have children : Children post (mask k (images P b')) fb t_ (flags a r epoch) := by
    intro e mem
    obtain ⟨_,_,y,rfl,seat,_⟩ := aligned matched mem
    exact ⟨y,rfl,by rw [flags_];exact seat.mono (smaller _ _ _ _)⟩
  have local_ : Reserved P b' k (P.page t_.1) L := by
    rw [←address]
    exact design.restrict member (joint.allocated _ ready.active) (address.symm ▸ ready.reserved)
  have back := design.plugs member rfl ready.active links joint
  have source_ : Preserves source k :=
    design.source_ (zoneSet_mono (Finset.erase_subset ..))
      (fun _ _ rd => L.subset _ _ _ _ (ready.table.keys _ _ rd))
  refine ⟨writable_under ready local_ ?_ source_,visible.present ln children back.1 ready.active back.2⟩
  have same : store P t_=store post t_ := by simp only [store,tree,ln.tag]
  rw [Aligned,same]
  exact renamed ln matched

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
