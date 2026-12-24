module

public import DCH.Hull.ChartBucketRisePatchCross
import Mathlib.Tactic

/-! Independent visibility of an entire directory, its sidecar, and its tip in an ambient writable split. -/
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

open NavigationRepack (Resident)
open NavigationPublishSplit (Published available)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept Ref)
open Shield (More marker Visible Ordinary)
open NavigationSpliceRepack (hide localKept)
open Incremental.ResidentBase (Image emptyImage)
variable {α : Type} {addr token : α→ℕ} {tag : Point→ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α}
    {image : Image} {reg : ℕ} {item₁ item₂ : Item α}
    {A' B : Finset ℕ} {base heap : Rows 4}

structure Screen (addr token : α→ℕ) (fb : Row) (tag : Point→ℕ) (h : Rows 4)
    (reg : ℕ) (st : Sentinels.Symbolic.RecordKeys.Store α) : Prop where
  view_ : ∃root side lo hi header,Held h reg 0 (.ptr root) ∧ Held h reg 1 (.ptr header) ∧
    Held h header 3 (.ptr side) ∧ Ordinary addr h st root ∧
      NavigationSidecar.At addr token fb tag h st side lo hi
  bound : Bounds id (Carry.slot h) fb tag h (PageResidentMachine.item reg st.dir)

theorem Screen.more
    (old : Screen addr token fb tag base reg st) (keep_ : Kept base heap) :
    Screen addr token fb tag heap reg st := by
  obtain ⟨_,_,_,_,_,ptr,hdr,edge,raw,nav⟩ := old.view_
  exact ⟨⟨_,_,_,_,_,ptr.mono keep_,hdr.mono keep_,edge.mono keep_,raw.mono keep_,nav.mono keep_⟩,
    Carry.to_slot (old.bound.mono keep_)⟩

theorem free_screen
    (pub : NavigationPublishSplit.Published addr token fb tag h reg d hd image n ord nav st w)
    (vis : Visible addr token fb tag h reg hd st A) (num : Shield.Numeric h d A)
    (safe : A ⊆ (spare h reg d hd ord nav).keys)
    (free : ∀i,marker h d=some (.ptr i) → i∉A) :
    Screen addr token fb tag (Arena.project (mask h A)) reg st := by
  refine ⟨?_,free_bound pub vis num safe free⟩
  rw [spare_keys] at safe
  have off_ (i) (mem : i∈reg::d::hd::ord++nav) : i∉A :=
    fun bad => (Finset.mem_sdiff.mp (safe bad)).2 (List.mem_toFinset.mpr mem)
  obtain ⟨root,side,lo,hi,⟨_,read,ptr⟩,⟨_,head,edge⟩,raw,visible⟩ := vis
  obtain ⟨_,rd,link,_⟩ := pub.resident.base.ports
  rw [mask_project]
  exact ⟨root,side,lo,hi,hd,⟨_,(lookup_mask _ (off_ _ (by simp))).trans read,ptr⟩,
    ⟨_,(lookup_mask _ (off_ _ (by simp))).trans (LeafPage.data (localKept _ _ _ _ rd)),link⟩,
    ⟨_,(lookup_mask _ (off_ _ (by simp))).trans head,edge⟩,raw,visible⟩

def Screened (addr token : α→ℕ) (fb : Row) (tag : Point→ℕ) (h : Rows 6) (A : Finset ℕ)
    (p d reg : ℕ) (st : Sentinels.Symbolic.RecordKeys.Store α) :=
  ∀{hd v n ord nav},Resident h p d hd v n ord nav →
    Screen addr token fb tag (Arena.project (mask (spare h p d hd ord nav) A)) reg st

theorem screened
    (old : Resident h p d hd image n ord nav)
    (proof_ : Screen addr token fb tag (Arena.project (mask (spare h p d hd ord nav) A)) reg st) :
    Screened addr token fb tag h A p d reg st := by
  intro hd' v n' os ns other
  obtain ⟨rfl,rfl,rfl⟩ := directories_same old other
  exact proof_

theorem Screened.cross
    (support : Screened addr token fb tag h A p d reg st) :
    Cross h fb tag A p d (PageResidentMachine.item reg st.dir) :=
  fun physical => (support physical).bound

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
