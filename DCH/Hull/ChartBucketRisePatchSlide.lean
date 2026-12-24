module

public import DCH.Hull.ChartBucketRisePatchIntersection
import Mathlib.Tactic

/-! A secondary update preserves all lower reads in any fixed complement of the pending path. -/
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


def pane (c : Config) (m : Fleet) (h : Rows 6) (A : Finset ℕ) := mask (mask h A) (images c m)
theorem pane_kept (c : Config) (m : Fleet) (h : Rows 6) (A : Finset ℕ) : Preserves (pane c m h A) h :=
  fun _ _ rd => mask_keep _ _ _ _ (mask_keep _ _ _ _ rd)

theorem pane_old (c : Config) (m : Fleet) (h : Rows 6) (A : Finset ℕ) :
    Preserves (pane c m h A) (mask h (images c m)) :=
  NavigationSpliceRepack.hide (mask_keep h A) (images c m).toList

theorem kept_eq (a : Layout) (p : ℕ) (h : Rows 6) : a.kept p h=mask h (a.mask p).toFinset := by
  apply Finmap.ext_lookup
  intro i
  simp only [Layout.kept,externalHeap,mask_lookup,Layout.mask,Arena.clearedRows_lookup,List.mem_toFinset,
    List.mem_cons,List.mem_append]
  split_ifs <;> first | rfl | tauto

theorem as_pane (a : Layout) (p : ℕ) (h : Rows 6) (A : Finset ℕ) (c : Config) (m : Fleet) :
    mask (masked a p h A) (images c m) = pane c m h ((a.mask p).toFinset∪A) := by
  rw [masked,kept_eq,mask_union,mask_union,pane,mask_union,Finset.union_assoc]


namespace Slide
variable (mv : PageMotion c m h epoch fb p a e' b k out)
include mv


theorem guard (A : Finset ℕ) : Guarded (Arena.project (pane c m h A)) (hidden c m) := by
  have valid := (Flat.closed mv.archive.index.joint mv.pub).guarded
  have keep := NavigationSpliceRepack.projected (pane_old c m h A)
  exact ⟨fun _ hi _ rd => valid.shield _ hi _ (keep _ _ rd),
    fun _ hi _ rd => valid.clear _ hi _ (keep _ _ rd),
    fun _ hi _ rd _ ptr _ hit => valid.link _ hi _ (keep _ _ rd) _ ptr _ (keep _ _ hit)⟩

theorem same {row : Fin 6→Word}
    (rd : (pane c m h A).lookup i=some row) (eq : k.lookup i=h.lookup i) :
    (pane c b k A).lookup i=some row := by
  rw [pane,mask_lookup,mask_lookup] at rd
  split at rd
  · contradiction
  rename_i clean_
  split at rd
  · contradiction
  rename_i clear_
  have after_ := mv.shift (Finmap.mem_of_lookup_eq_some rd) clean_
  rw [pane,lookup_mask _ after_,lookup_mask _ clear_,eq,rd]

theorem memory (A : Finset ℕ) :
    Kept (mask (Arena.project (pane c m h A)) (hidden c m)) (Arena.project (F:=4) (pane c b k A)) := by
  rw [←mask_project]
  apply NavigationSpliceRepack.projected
  intro i row rd
  rw [mask_lookup] at rd
  split at rd
  · contradiction
  rename_i free
  apply same mv rd
  by_cases page_ : i∈c.pages
  · exact mv.step.pages _ page_
  exact mv.step.frame.rows _ (Finmap.mem_of_lookup_eq_some (pane_kept c m h A i row rd))
    (fun hit => free (Finset.mem_sdiff.mpr ⟨hit,page_⟩))

theorem page_ {f : Fin 4} (member : i∈c.pages)
    (old : Held (Arena.project (pane c m h A)) i f w) :
    Held (Arena.project (pane c b k A)) i f w := by
  obtain ⟨_,rd,ptr⟩ := old
  obtain ⟨_,hit,rfl⟩ := LeafPage.Numeric.physical rd
  exact ⟨_,LeafPage.data (same mv hit (mv.step.pages _ member)),ptr⟩

theorem header {side : ℕ} (member : i∈c.pages)
    (first : Held (Arena.project (pane c m h A)) i 1 (.ptr j))
    (old : Held (Arena.project (pane c m h A)) j 3 (.ptr side)) :
    Held (Arena.project (pane c b k A)) j 3 (.ptr side) := by
  obtain ⟨_,rd,ptr⟩ := first
  obtain ⟨_,hit,edge,_⟩ := (mv.archive.index.joint.fleet.slots _ member).ports
  have lift := pane_kept c m h A
  obtain rfl := Option.some.inj ((NavigationSpliceRepack.projected lift _ _ rd).symm.trans (LeafPage.data hit))
  have eq : j=(m i).header := Word.ptr.inj (ptr.symm.trans edge)
  subst j
  obtain ⟨_,look,link⟩ := old
  obtain ⟨_,read,rfl⟩ := LeafPage.Numeric.physical look
  obtain ⟨now,new_,same_,_⟩ := mv.headers member (lift _ _ read)
  have free : (m i).header∈(mask h A).keys := Finmap.mem_of_lookup_eq_some (mask_keep _ _ _ _ read)
  rw [mask_keys] at free
  have current : (pane c b k A).lookup (m i).header=some now := by
    rw [pane,lookup_mask _ (mv.header_off member),lookup_mask _ (Finset.mem_sdiff.mp free).2,new_]
  exact ⟨_,LeafPage.data current,same_.trans link⟩

end Slide

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
