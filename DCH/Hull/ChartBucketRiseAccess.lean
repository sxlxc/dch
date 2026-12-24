module

public import DCH.Hull.ChartBucketRiseReserved
import Mathlib.Tactic

/-! Transfer the append history of terminal seats into the separate
writable complements after the two new head descriptors have been installed. -/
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


structure Writable (c : Config) (m : Fleet) (h source : Rows 6) (fb : Row) (z : Parent) (a : Layout) :
    Prop where
  active : c.active z.1
  reserved : Reserved c m h (c.page z.1) a
  table : Table c h source fb z a
  align : Aligned c (masked a (c.page z.1) h (images c m)) fb z a

theorem renamed {names : Names} {hd' : ℕ}
    (ln : Linked c post m b src dst epoch z l k' p hd hd' f fb A names)
    (rows : List.Forall₂ (Located c h fb keys) cs es) :
    List.Forall₂ (Located post h fb keys) cs es := by
  induction rows with
  | nil => exact .nil
  | cons r _ ih =>
    obtain ⟨y,rfl,seat,desc⟩ := r
    refine .cons ⟨y,?_,ln.seat seat,?_⟩ ih
    · simp only [PairPage.item,PairPage.name,ln.tag]
    · rw [(ln.old _ seat.live).2.1]
      exact desc

variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)
include all_


theorem held {p' : ℕ}
    (kept : Preserves (a.kept (c.page z.1) u.heap) (a'.kept p' v.heap)) :
    Preserves source (a'.kept p' (mask dst.heap frame.keys)) ∧
      Preserves (masked a (c.page z.1) u.heap (frame.keys∪images post b))
        (masked a' p' (mask dst.heap frame.keys) (images P b')) := by
  have keep : Preserves (a.kept (c.page z.1) u.heap) (a'.kept p' dst.heap) := by
    intro i row rd
    have free := off (Finmap.mem_of_lookup_eq_some (kept _ _ rd))
    exact (a'.outside _ _ free).trans (all_.previous _ _ rd)
  constructor
  · intro i row rd
    have free := all_.intact.free i (Finmap.mem_of_lookup_eq_some rd)
    rw [kept_mask,masked,lookup_mask _ free]
    exact keep _ _ (all_.st.payload _ _ rd)
  · rw [masked_union,all_.ln.images]
    exact NavigationSpliceRepack.hide keep _

theorem access {idx : ℕ} {side_ : Side} {a' : Layout}
    (res : Reserved P b' (mask dst.heap frame.keys) (P.page idx) a') (act : P.active idx)
    (kept : Preserves (a.kept (c.page z.1) u.heap) (a'.kept (P.page idx) v.heap))
    (rows : List.Forall₂ (Located post (masked a (c.page z.1) u.heap (frame.keys∪images post b))
      fb a'.slot) a'.children es)
    (same : PageCollectMachine.items (store P (idx,side_)).dir=es)
    (nd : (a'.children.map Cell.descriptor).Nodup) (len : es.length=side_.arity)
    (ordinary : a'.ordinary.length≤1+12*es.length)
    (history : a'.history.length≤4+6*NavigationTraversal.count (namedSide c side_).dir)
    (canonical : NavigationTraversal.Canonical (namedSide c side_).dir) :
    Writable P b' (mask dst.heap frame.keys) source fb (idx,side_) a' := by
  obtain ⟨keys,low⟩ := held all_ kept
  have align : Aligned P (masked a' (P.page idx) (mask dst.heap frame.keys) (images P b'))
      fb (idx,side_) a' := by
    rw [Aligned,same]
    exact move (renamed all_.ln rows) low
  have store_ : store P (idx,side_)=namedSide c side_ := by
    change namedSide P side_=_
    simp only [namedSide,all_.ln.tag,all_.st.g.tag]
  have pur := res.physical
  refine ⟨act,res,⟨⟨_,_,pur.contents⟩,pur.spine,pur.head,nd,rows.length_eq.trans len,?_,?_,
    pur.live,keys,?_,move align (mask_keep _ _)⟩,align⟩
  · rw [len] at ordinary
    exact ordinary
  · rw [store_]
    exact history
  · rw [store_]
    exact canonical

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
