module

public import DCH.Hull.ChartBucketRisePatchTrioStored
import Mathlib.Tactic

/-! Refresh a hierarchy's search display under any fixed caller mask when a split updates the secondary images. -/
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

variable {tX : Tier n}
open NavigationBuildMachine (Bounds)
open Patch (Foot Pin Shell Ports)

namespace Slide
variable (mv : PageMotion c m h epoch fb p a e' b k out)
include mv

theorem relabel (shown : Display c m (pane c m h A) fb n tX w) :
    physicalSlots c (pane c m h A) n (tree c n tX)=
    physicalSlots (atExtra c e') (pane c b k A) n (tree (atExtra c e') n tX) := by
  obtain ⟨a,b_,one,two,three⟩ := shown.low (fleet_headers mv.archive.index.joint (pane_kept c m h A))
  have active := shown.present.1
  have addr : Locate.addr c n (tree c n tX)=c.page (Sentinels.Symbolic.self n tX).addr := by
    simp only [Locate.addr,tree,self_named,Site.named]
  rw [addr] at one
  have member := mv.archive.index.joint.allocated _ active
  have current : Carry.Low (Arena.project (pane c b k A)) (c.page (Sentinels.Symbolic.self n tX).addr)
      (physicalSlots c (pane c m h A) n (tree c n tX)) :=
    ⟨a,b_,page_ mv member one,header mv member one two,side_ mv (side_rows mv active one two) three⟩
  rw [←addr] at current
  exact (Carry.low_eq current).symm

theorem display (shown : Display c m (pane c m h A) fb n tX w) :
    Display (atExtra c e') b (pane c b k A) fb n tX w := by
  induction n generalizing w with
  | zero =>
    rw [Display] at shown
    rw [shown.1]
    exact display_tip (seat mv shown.2)
  | succ n ih =>
    have pass := memory mv A
    have guarded := guard mv A
    have ptr_ := relabel mv shown
    rw [Display] at shown ⊢
    obtain ⟨⟨active,v,rd,link⟩,⟨side,rfl,view_⟩,children⟩ := shown
    have labels (e) (mem : e∈PageCollectMachine.items (tree c (n+1) tX).2.dir) :
        physicalSlots c (pane c m h A) n e.data=
        physicalSlots (atExtra c e') (pane c b k A) n e.data := by
      obtain ⟨a,hit,eq⟩ := child_label (c:=c) (t:=tX) mem
      obtain ⟨_,child⟩ := children a hit
      rw [←eq];exact relabel mv child
    have member := mv.archive.index.joint.allocated _ active
    have head : Held (Arena.project (pane c m h A)) (c.page tX.1) 1 (.ptr (m (c.page tX.1)).header) :=
      ⟨_,LeafPage.data rd,fleet_headers (c:=c) mv.archive.index.joint (pane_kept c m h A) _ active _ rd⟩
    have edge := header mv member head view_.edge
    refine ⟨⟨active,v,same mv rd (mv.step.pages _ member),link⟩,⟨side,rfl,?_,?_,?_⟩,?_⟩
    · obtain ⟨row,r,lk,ptr,path⟩ := view_.numeric
      exact ⟨row,r,same mv lk (mv.step.pages _ member),ptr,(guarded.query path).mono pass⟩
    · obtain ⟨hi,nav⟩ := view_.historical
      rw [←ptr_]
      obtain ⟨j,d,key,lk,path,rest⟩ := ((guarded.sidecar nav).mono pass).get
      exact ⟨hi,j,d,key,lk,seek_slots path labels,rest⟩
    · rw [mv.step.headers];exact edge
    · intro e he
      obtain ⟨_,child⟩ := children _ he
      exact ⟨_,ih child⟩
end Slide

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
