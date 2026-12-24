module

public import DCH.Hull.ChartBucketRisePatchTrioGlass
import Mathlib.Tactic

/-! Use the independently projected directory to recover the protected root and search view for subsequent operations. -/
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

theorem Screen.present {t : Parent}
    (ln : Linked c P m b src dst epoch z l k' p hd hd' f fb A names)
    (view_ : Screen (Locate.addr c 0) f fb c.tag (Arena.project h) (P.page t.1) (store c t))
    (kids : Children c h fb t f)
    (back : Back P h t.1)
    (active : P.active t.1)
    (hdr : Held (Arena.project h) (P.page t.1) 1 (.ptr (b (P.page t.1)).header)) :
    (∃w,Display P b h fb 1 t w) ∧ ReadyRoot P h fb 0 t := by
  obtain ⟨rt,side,low,high,header,⟨_,read,ptr⟩,field,edge,raw,nav⟩ := view_.view_
  obtain ⟨page,rd,arg⟩ := back
  obtain rfl := Option.some.inj (read.symm.trans (LeafPage.data rd))
  obtain rfl := Word.ptr.inj (Carry.field_unique field hdr)
  have same : store P t=store c t := by simp only [store,tree,ln.tag]
  have ids (e) (he : e∈PageCollectMachine.items (store c t).dir) :
      Locate.addr P 0 e.data=Locate.addr c 0 e.data := by
    obtain ⟨y,rfl,res⟩ := kids e he
    exact (ln.old _ res.live).2.1
  refine ⟨⟨_,display_root (f:=f) (side:=side) (left_:=low) (right_:=high) ?_ active hdr⟩,?_⟩
  · refine ⟨?_,?_,edge,?_⟩
    · rw [same]
      exact ⟨page,rt,rd,ptr,arg,ordinary_names ids raw⟩
    · rw [same,ln.tag]
      exact side_names ids nav
    · rw [same]
      intro e he
      obtain ⟨y,eq,res⟩ := kids _ he
      exact ⟨y,eq.trans (by simp only [PairPage.item,PairPage.name,ln.tag]),ln.seat res⟩
  · have bound := view_.bound
    rw [show store c t=namedSide c t.2 from rfl,namedSide,Carry.datum_eq] at bound
    unfold ReadyRoot
    rw [Carry.key_node,Carry.datum,ln.tag]
    exact bound

theorem Zoning.plugs
    (design : Zoning c m h source ids layout_ marks)
    (mem : i∈ids)
    (eq : A=outsideZones c layout_ marks ids i)
    (active : c.active i) (live : Back c h i)
    (joint : Joint c.registry c.extra c.pages c.page c.point h db.links m) :
    let k := mask (mask h A) (images c m)
    Back c k i ∧ Held (Arena.project k) (c.page i) 1 (.ptr (m (c.page i)).header) := by
  have free : c.page i∉A := by
    rw [eq]
    exact Finset.disjoint_left.mp (design.others mem)
      (Finset.mem_insert_of_mem (List.mem_toFinset.mpr List.mem_cons_self))
  have pages := joint.allocated _ active
  have away : c.page i∉images c m := fun hit => (images_off joint hit pages).1 rfl
  obtain ⟨v,rd,back⟩ := live
  obtain ⟨_,read,ptr,_⟩ := (joint.fleet.slots _ pages).ports
  obtain rfl := Option.some.inj (rd.symm.trans read)
  have hit := (lookup_mask (mask h A) away).trans ((lookup_mask h free).trans rd)
  exact ⟨⟨_,hit,back⟩,⟨_,LeafPage.data hit,ptr⟩⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
