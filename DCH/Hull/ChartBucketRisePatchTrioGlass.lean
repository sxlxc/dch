module

public import DCH.Hull.ChartBucketRisePatchScreenDivide
public import DCH.Hull.ChartBucketRisePatchForeignSeat
import Mathlib.Tactic

/-! Reassemble each child's physical view under the complement of its sibling's rows and all secondary images. -/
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

variable {remaining : Finset ℕ} {Z : Sentinels.Symbolic.RecordKeys.Store Named}

theorem Screen.except
    (old : Screen addr token fb tag base reg st)
    (pass : Patch.Foreign base heap p)
    (ne : reg≠p) (clear : ∀e∈PageCollectMachine.items st.dir,addr e.data≠p) :
    Screen addr token fb tag heap reg st := by
  obtain ⟨_,_,_,_,_,ptr,hdr,edge,raw,nav⟩ := old.view_
  exact ⟨⟨_,_,_,_,_,pass.edge ptr (by intro bad;cases bad),pass.edge hdr (by intro bad;cases bad),
    pass.edge edge (by intro bad;cases bad),pass.directoryAt raw clear,pass.nav nav clear⟩,
    Carry.to_slot (pass.bounds old.bound ne)⟩

theorem Screened.transfer {page_ : ℕ}
    (ln : Linked post P b b' v dst epoch z l k' p a.header hd (flags a r epoch) fb
      (frame.keys∪images post b) names)
    (fresh : ∀i∈v.heap.keys,i∉remaining)
    (proof_ : Screened addr token fb tag v.heap ((frame.keys∪images post b)∪(cells a'.children).toFinset)
      reg a'.descriptor page_ st)
    (rep : Resident v.heap reg a'.descriptor a'.header image n a'.ordinary a'.history) :
    let h := mask dst.heap frame.keys
    let k := mask h (remaining∪(a'.mask reg).toFinset)
    Screen addr token fb tag (Arena.project (mask k (images P b'))) page_ st := by
  have now := proof_ rep
  rw [around] at now
  have via : Kept (Arena.project v.heap) (Arena.project (F:=4) dst.heap) :=
    fun i row rd => NavigationSpliceRepack.projected ln.top.save i row (ln.add.project i row rd)
  apply now.more
  rw [mask_project,mask_project,mask_project,mask_project,ln.images]
  intro i row rd
  rw [mask_lookup] at rd
  split at rd
  · contradiction
  rename_i off_
  have live : i∈v.heap.keys := (Arena.project_keys _) ▸ Finmap.mem_of_lookup_eq_some rd
  have ext : i∉frame.keys∪images post b := fun hi =>
    off_ (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
  have out : i∉remaining∪(a'.mask reg).toFinset := by
    intro hit
    rcases Finset.mem_union.mp hit with hit|hit
    · exact fresh i live hit
    rcases mask_iff.mp (List.mem_toFinset.mp hit) with mem|mem
    · exact off_ (Finset.mem_union_right _ (List.mem_toFinset.mpr mem))
    exact off_ (Finset.mem_union_left _ (Finset.mem_union_right _ (List.mem_toFinset.mpr mem)))
  have free := not_or.mp (fun hit => ext (Finset.mem_union.mpr hit))
  rw [lookup_mask _ free.2,lookup_mask _ out,lookup_mask _ free.1];exact via _ _ rd

theorem through_marker {page_ : ℕ}
    (old : Screen addr token fb tag (Arena.project (mask (mask h (remaining∪(a.mask p).toFinset))
      (images c m))) page_ st)
    (phys : Storage h p slot a) (ptr : marker h a.descriptor=some (.ptr i))
    (ne : page_≠p)
    (clear : ∀e∈PageCollectMachine.items st.dir,addr e.data≠p) :
    Screen addr token fb tag (Arena.project (mask (mask h (remaining∪envelope a p i))
      (images c m))) page_ st := by
  let A := remaining∪(a.mask p).toFinset
  have pass : ExceptMarker (mask (mask h A) (images c m)) (mask (mask (mask h A) (images c m)) {i}) p :=
    except_mask phys ptr (fun _ _ rd => mask_keep _ _ _ _ (mask_keep _ _ _ _ rd))
  have next := old.except pass.project ne clear
  have eq : A∪(images c m∪{i})=(remaining∪envelope a p i)∪images c m := by
    ext j
    simp only [A,envelope,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [mask_union,mask_union,eq] at next
  rw [mask_union];exact next

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
