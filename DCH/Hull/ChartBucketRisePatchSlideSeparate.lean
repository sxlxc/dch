module

public import DCH.Hull.ChartBucketRisePatchSlideRoom
import Mathlib.Tactic

/-! Re-establish lower search support and the protected source after changing secondary images. -/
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


theorem lower_move (mv : PageMotion c m h epoch fb (c.page parent.1) a e' b k out)
    (data : Data c m h source fb n height parent a)
    (old : lowerSafe c fb h x height parent remaining) :
    lowerSafe c fb k x height parent remaining := by
  obtain ⟨_,_,_,_,before_,_,after_⟩ := locate data x (fun _ _ => rfl)
  intro e mem
  have observed : ∃u,Edge c m h fb (c.page parent.1) a u e := by
    rcases List.mem_append.mp mem with left|right
    · exact find_entry before_ left
    · exact find_entry after_ right
  obtain ⟨_,_,tip,j,live,site⟩ := observed
  have read := old _ mem
  rw [region,←mask_project] at read
  have held := meet_bound read tip.2
  have next := Slide.bounds (A:=remaining) mv live site held
  rw [region,←mask_project]
  exact Carry.to_slot (next.mono (NavigationSpliceRepack.projected (mask_keep (mask k remaining) _)))

theorem Separate.renew
    (mv : PageMotion c m h epoch fb (c.page z.1) a e' b k out)
    (input : Preserves source (frozen c m h))
    (old : Separate c h source fb z a remaining)
    (present : remaining⊆k.keys)
    (rows : Aligned c (masked a (c.page z.1) h (images c m)) fb z a) :
    Separate (atExtra c e') k source fb z a remaining := by
  have clean (i) (hi : i∈remaining) : i∉a.mask (c.page z.1) := off (old.live hi)
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (present hi)
    exact Finmap.mem_of_lookup_eq_some ((a.outside _ _ (clean _ hi)).trans rd)
  · have mixed := align_meet old.aligned rows
    have compare_ := as_pane a (c.page z.1) h remaining c m
    unfold masked at compare_
    rw [compare_] at mixed
    have moved := mixed.imp (fun _ _ r => Slide.located mv r)
    rw [←as_pane] at moved
    exact move moved (mask_keep _ _)
  · intro i row rd
    have prior_ := old.source_ _ _ rd
    rw [masked,mask_lookup] at prior_
    split at prior_
    · contradiction
    rename_i away
    rw [←mv.unchanged] at input
    have next := mask_keep _ _ _ _ (input _ _ rd)
    exact (lookup_mask _ away).trans
      ((a.outside _ _ (off (Finmap.mem_of_lookup_eq_some prior_))).trans next)
  · intro i hit
    rw [marker,mv.descriptor] at hit
    exact old.tip i hit

theorem envelope_live
    (physical : Storage h p slot a)
    (here : marker h a.descriptor=some (.ptr i)) :
    envelope a p i⊆h.keys :=
  Finset.insert_subset_iff.mpr ⟨marker_live physical here,
    fun _ hit => physical.live _ (List.mem_toFinset.mp hit)⟩

theorem disjoint_images
    (resident : Reserved c m h p a)
    (joint : Joint c.registry c.extra c.pages c.page c.point h db.links m)
    (member : p∈c.pages) : Disjoint (a.mask p).toFinset (images c m) := by
  apply Finset.disjoint_left.mpr
  intro i hi hit
  have free := images_off joint hit member
  exact resident.private_ i (images_inside _ _ hit) free.1
    (fun eq => free.2 (eq.trans resident.physical.header)) (List.mem_toFinset.mp hi)

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
