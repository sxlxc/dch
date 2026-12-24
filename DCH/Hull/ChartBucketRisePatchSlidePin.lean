module

public import DCH.Hull.ChartBucketRisePatchSlideBounds
import Mathlib.Tactic

/-! Preservation of the exact endpoint pointers captured at a parent tip. -/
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


theorem pin_move (active : c.active j) (site : addr entry_.data=c.page j)
    (old : Pin addr labels fb c.tag (Arena.project (pane c m h A)) entry_ pin i)
    (bound : Bounds addr labels fb c.tag (Arena.project (pane c m h A)) entry_) :
    Pin addr labels fb c.tag (Arena.project (pane c b k A)) entry_ pin i := by
  have member := mv.archive.index.joint.allocated _ active
  have pageMember : addr entry_.data∈c.pages := site.symm ▸ member
  have guarded := guard mv A
  have keep := memory mv A
  obtain ⟨a₀,s₀,g,page₀,header₀,lo₀,hi₀,lower,upper⟩ := old.pair
  obtain ⟨a₁,s₁,g',page₁,header₁,_,hi₁,_,cut,_⟩ := bound.get
  obtain rfl := Word.ptr.inj (Carry.field_unique page₀ page₁)
  obtain rfl := Word.ptr.inj (Carry.field_unique header₀ header₁)
  obtain rfl := Word.ptr.inj (Carry.field_unique hi₀ hi₁)
  have outside := side_rows mv active (site ▸ page₀) header₀
  have supply := old.supply
  refine ⟨⟨supply.port,keep _ _ (guarded.refer supply.desc rfl supply.lower rfl),
      keep _ _ (guarded.shield.first supply.lower rfl),keep _ _ (guarded.shield.first supply.upper rfl),
      (guarded.query supply.dir).mono keep,Patch.keep_key (guarded.shield.key supply.low) keep,
      Patch.keep_key (guarded.shield.key supply.high) keep,(guarded.shield.cut supply.cut).mono keep,supply.valid⟩,
    page_ mv pageMember old.ptr,a₀,s₀,g,page_ mv pageMember page₀,header mv pageMember page₀ header₀,
    side_ mv outside lo₀,side_ mv outside hi₀,?_,?_⟩
  · obtain ⟨_,_,_,rd,_⟩ := supply.cut
    obtain ⟨_,hit,ptr⟩ := lower
    obtain rfl := Option.some.inj (hit.symm.trans rd)
    exact ⟨_,keep _ _ (guarded.shield.first rd rfl),ptr⟩
  · obtain ⟨_,_,_,rd,_⟩ := cut
    obtain ⟨_,hit,ptr⟩ := upper
    obtain rfl := Option.some.inj (hit.symm.trans rd)
    exact ⟨_,keep _ _ (guarded.shield.first rd rfl),ptr⟩

theorem on_pin {e₁ : Item ℕ} {flags flags' : ℕ→ℕ}
    (old : Pin id flags fb c.tag (Arena.project h) e₁ pin i)
    (active : c.active j) (site : e₁.data=c.page j)
    (bound : Bounds id flags' fb c.tag (Arena.project (masked a p h (images c m))) e₁) :
    Pin id (Carry.slot (Arena.project k)) fb c.tag (Arena.project k) e₁ pin i := by
  have unhide : Preserves (masked a p h (images c m)) (pane c m h ∅) := by
    rw [pane,mask_empty]
    exact NavigationSpliceRepack.hide (a.subset p h) (images c m).toList
  have usable := bound.mono (NavigationSpliceRepack.projected unhide)
  have sub := old.restrict usable (fun _ _ rd => rd) (NavigationSpliceRepack.projected (pane_kept _ _ _ _))
  exact pin_lift (pin_move mv active site sub usable) (NavigationSpliceRepack.projected (pane_kept _ _ _ _))

end Slide

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
