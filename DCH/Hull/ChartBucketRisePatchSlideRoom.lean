module

public import DCH.Hull.ChartBucketRisePatchSlidePin
import Mathlib.Tactic

/-! A secondary update may change header fields while preserving the fourth field, the completed layout, and every historical tip. -/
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

open Patch (Pin Foot Ports Shell Meet)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept Ref)
open Carry (key)
variable {α : Type} {addr labels labels' : α→ℕ} {tag : Point→ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α} {entry_ : Item α}
    {t_ : Rows 6} {f_ : Shell} {pin : Ports} {cell : Cell} {A' B remaining above : Finset ℕ}
    {base : Rows 4} {layout_ : ℕ→Layout} {ids : Finset ℕ}


namespace Slide
variable (mv : PageMotion c m h epoch fb p a e' b k out)
include mv


theorem history (hi : i∈a.history) :
    (Arena.project (F:=4) k).lookup i=(Arena.project h).lookup i := by
  have no : i≠a.header := fun eq => mv.contents.external.2.1 (eq ▸ hi)
  rw [Arena.project_lookup,Arena.project_lookup,mv.steady (i:=i) (by simp [Layout.mask,hi]) no]

theorem houses (old : Houses h a f_ pin A) (where_ : f_.page=p) (mem : f_.side∈a.history) :
    Houses k a f_ pin A := by
  have same : marker k a.descriptor=some (.ptr f_.mark) := by
    rw [marker,mv.descriptor];exact old.mark
  obtain ⟨r,read⟩ := old.face.page
  obtain ⟨u,v,header_⟩ := old.face.desc
  refine ⟨old.desc,old.header,⟨⟨r,?_⟩,⟨u,v,?_⟩,?_,
    (history mv mem).trans old.face.side,(history mv old.low).trans old.face.low,
    (history mv old.high).trans old.face.high,?_⟩,old.group,old.low,old.high⟩
  · exact (show (Arena.project (F:=4) k).lookup f_.page=(Arena.project h).lookup f_.page by
      rw [where_,Arena.project_lookup,Arena.project_lookup,mv.step.pages _ mv.member]).trans read
  · exact (show (Arena.project (F:=4) k).lookup f_.descriptor=(Arena.project h).lookup f_.descriptor by
      rw [←old.desc,Arena.project_lookup,Arena.project_lookup,mv.descriptor]).trans header_
  · obtain ⟨_,rd,ptr⟩ := old.face.header
    obtain ⟨_,hit,rfl⟩ := LeafPage.Numeric.physical rd
    rw [←old.header,mv.header] at hit ⊢
    obtain ⟨_,next,same_,_⟩ := mv.headers mv.member hit
    exact ⟨_,LeafPage.data next,same_.trans ptr⟩
  · obtain ⟨_,idx,rd,arg,_,point⟩ := mv.tip.1.descriptor
    have live := (exposed (a:=a) (h:=k) rd).2.2
    rw [marker,live,Option.map_some] at same
    obtain rfl := Word.ptr.inj (arg.symm.trans (Option.some.inj same))
    rw [where_]
    rw [←NavigationSpliceRepack.projectedCore] at point
    exact NavigationSpliceRepack.projected (a.subset p k) _ _ point

end Slide

theorem find_entry {es : List (Item ℕ)} {e₁ : Item ℕ}
    (rows : List.Forall₂ (Edge c m h fb p a) cs es) (mem : e₁∈es) :
    ∃u,Edge c m h fb p a u e₁ := by
  induction rows with
  | nil => contradiction
  | cons head _ ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ⟨_,head⟩
    exact ih tail

theorem room_move (mv : PageMotion c m h epoch fb (c.page parent.1) a e' b k out)
    (data : Data c m h source fb n height parent a)
    (old : Room h fb c.tag (c.page parent.1) a (namedStore c c.page (height+1) parent)) :
    Room k fb c.tag (c.page parent.1) a (namedStore c c.page (height+1) parent) := by
  obtain ⟨f,pin,A,page_,arity,held,side_,apart,lay⟩ := old
  refine ⟨f,pin,A,page_,arity,Slide.houses mv held page_ side_,side_,apart,lay.move ?_ ?_⟩
  · intro i hi
    exact Slide.history mv (List.mem_toFinset.mp (held.group hi))
  · intro e mem v arg borrowed
    obtain ⟨_,_,tip,j,live,site⟩ := find_entry (data.children c.page (fun _ _ => rfl)) mem
    exact Slide.on_pin mv borrowed live site tip.2

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
