module

public import DCH.Hull.ChartBucketRisePatchTrioMotion
import Mathlib.Tactic

/-! The header image may change while the ordinary, navigation and descriptor rows stay fixed. -/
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

variable {f_ : Shell} {pin : Ports}
open NavigationSpliceRepack (projected)

theorem Houses.reframe (old : Houses h a f_ pin A)
    (same : ∀i∈f_.region,(Arena.project (F:=4) k).lookup i=(Arena.project h).lookup i) :
    Houses k a f_ pin A := ⟨old.desc,old.header,old.face.move same,old.group,old.low,old.high⟩

theorem Houses.renew_mask
    (mv : PageMotion c m h epoch fb p a e' b k out)
    (res : Reserved (atExtra c e') b k p a)
    (old : Houses (mask h (images c m)) a f_ pin A)
    (where_ : f_.page=p) (mem : f_.side∈a.history) :
    Houses (mask k (images c b)) a f_ pin A := by
  have prior : Houses h a f_ pin A := by
    apply old.reframe
    intro i hi
    obtain ⟨v,hit⟩ := Finmap.mem_iff.mp (old.face.live hi)
    exact (NavigationSpliceRepack.projected (mask_keep h _) _ _ hit).trans hit.symm
  have next := Slide.houses mv prior where_ mem
  have covers := next.covers mem
  rw [where_] at covers
  have avoid := disjoint_images res mv.step.joint mv.member
  apply next.reframe
  intro i hi
  rw [mask_project]
  apply lookup_mask
  rcases Finset.mem_insert.mp (covers (Finset.mem_union_left _ hi)) with rfl|hit
  · exact res.tip _ next.mark
  exact Finset.disjoint_left.mp avoid hit

theorem Slide.local_row
    (mv : PageMotion c m h epoch fb p a e' b k out)
    (res : Reserved (atExtra c e') b k p a)
    (mem : i∈a.mask p)
    (ne : i≠a.header) :
    (Arena.project (F:=4) (mask k (images c b))).lookup i=
      (Arena.project (mask h (images c m))).lookup i := by
  have fresh : i∉images c b := Finset.disjoint_left.mp (disjoint_images res mv.step.joint mv.member)
    (List.mem_toFinset.mpr mem)
  have old : i∉images c m := fun hit => off (images_kept mv.archive.index.joint mv.member mv.header mv.safe hit) mem
  rw [mask_project,mask_project,lookup_mask _ fresh,lookup_mask _ old,Arena.project_lookup,
    Arena.project_lookup,mv.steady mem ne]

theorem Slide.local_pin {e₁ : Item ℕ} {flags : ℕ→ℕ}
    (mv : PageMotion c m h epoch fb p a e' b k out)
    (active : c.active j) (site : e₁.data=c.page j)
    (old : Pin id (Carry.slot (Arena.project (mask h (images c m)))) fb c.tag
      (Arena.project (mask h (images c m))) e₁ pin i)
    (bound : Bounds id flags fb c.tag (Arena.project (masked a p h (images c m))) e₁) :
    Pin id (Carry.slot (Arena.project (mask k (images c b)))) fb c.tag
      (Arena.project (mask k (images c b))) e₁ pin i := by
  have full := Carry.to_slot (bound.mono (NavigationSpliceRepack.projected (smaller a p h _)))
  have ready := Slide.pin_move (A:=∅) (addr:=id) (entry_:=e₁) (pin:=pin) (i:=i)
      (labels:=Carry.slot (Arena.project (mask h (images c m)))) mv active site (by rw [pane,mask_empty];exact old)
    (by rw [pane,mask_empty];exact full)
  rw [pane,mask_empty] at ready
  exact pin_lift ready (fun _ _ rd => rd)

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
