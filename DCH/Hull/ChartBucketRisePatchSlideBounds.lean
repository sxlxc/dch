module

public import DCH.Hull.ChartBucketRisePatchSlide
import Mathlib.Tactic

/-! Retain every endpoint and paired read through a secondary update in a restricted heap. -/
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


theorem side_rows {r s g : ℕ} (active : c.active r)
    (initial : Held (Arena.project (pane c m h A)) (c.page r) 1 (.ptr g))
    (second : Held (Arena.project (pane c m h A)) g 3 (.ptr s)) :
    s∉hidden c m := by
  have member := mv.archive.index.joint.allocated _ active
  obtain ⟨_,_,_,_,_,hd,edge,hit,_⟩ := mv.archive.limits _ active
  obtain ⟨_,rd,ptr⟩ := initial
  obtain ⟨_,read,here,_⟩ := (mv.archive.index.joint.fleet.slots _ member).ports
  have up := NavigationSpliceRepack.projected (pane_kept c m h A)
  obtain rfl := Option.some.inj ((up _ _ rd).symm.trans (LeafPage.data read))
  have eq : g=(m (c.page r)).header := Word.ptr.inj (ptr.symm.trans here)
  rw [eq] at second
  have same_ := Up.descriptor (second.mono up) ⟨_,LeafPage.data hd,edge⟩
  have off : s∉c.area m := same_.symm ▸ Finset.disjoint_left.mp mv.archive.apart (Finmap.mem_of_lookup_eq_some hit)
  exact fun mem => off (Finset.mem_sdiff.mp mem).1

theorem side_ {g : Fin 4} (away : i∉hidden c m)
    (old : Held (Arena.project (pane c m h A)) i g w) : Held (Arena.project (pane c b k A)) i g w := by
  obtain ⟨v,rd,ptr⟩ := old
  exact ⟨v,memory mv A _ _ ((lookup_mask _ away).trans rd),ptr⟩

theorem bounds (live : c.active j) (where_ : addr entry_.data=c.page j)
    (bound : Bounds addr labels fb c.tag (Arena.project (pane c m h A)) entry_) :
    Bounds addr labels fb c.tag (Arena.project (pane c b k A)) entry_ := by
  have member := mv.archive.index.joint.allocated _ live
  have guarded := guard mv A
  have keep := memory mv A
  obtain ⟨i,s,t,first,second,lo,hi,lk,rk,valid,other⟩ := bound.get
  have initial : Held _ (c.page j) 1 (.ptr i) := where_ ▸ first
  have no := side_rows mv live initial second
  refine ⟨?_,i,s,t,?_,header mv member initial second,side_ mv no lo,side_ mv no hi,
    (guarded.shield.cut lk).mono keep,(guarded.shield.cut rk).mono keep,valid,other⟩
  · intro e mem
    obtain rfl := (List.mem_singleton.mp mem).symm
    obtain ⟨v,d,hit,ptr,ref⟩ := bound.indexed _ List.mem_cons_self
    refine ⟨v,d,?_,ptr,(guarded.ref ref).mono keep⟩
    apply keep
    have present : addr entry_.data∉hidden c m := fun mem => (Finset.mem_sdiff.mp mem).2 (where_.symm ▸ member)
    rw [mask_lookup,ite_eq_right present];exact hit
  · rw [where_];exact page_ mv member initial

theorem seat (old : Seat c (pane c m h A) fb y n) :
    Seat (atExtra c e') (pane c b k A) fb y n := by
  have member := mv.archive.index.joint.allocated _ old.live
  obtain ⟨v,read,top,back⟩ := old.page
  refine ⟨old.live,⟨v,same mv read (mv.step.pages _ member),top,back⟩,?_,?_⟩
  · intro α addr label node where_ cell
    exact bounds (c:=c) mv old.live where_ (old.use.bound addr label node where_ cell)
  · obtain ⟨_,_,_,_,_,_,_,cut,_⟩ := (old.tip (Locate.addr c 0) (fun _ => n) rfl rfl).get
    exact ((guard mv A).shield.hold cut old.use.closed).mono (memory mv A)

theorem located (old : Located c (pane c m h A) fb keys cell e) :
    Located (atExtra c e') (pane c b k A) fb keys cell e := by
  obtain ⟨y,rfl,row,ptr⟩ := old
  exact ⟨y,rfl,seat mv row,page_ mv (mv.archive.index.joint.allocated _ row.live) ptr⟩

end Slide

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
