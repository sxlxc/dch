module

public import DCH.Hull.ChartBucketRisePatchCrossBuild
import Mathlib.Tactic

/-! Localize each forest's reads outside the other half of the child-cell list. -/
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
open PagePackMachine (Forest)
open Shield (More marker Visible)
open NavigationSpliceRepack (hide localKept)
open NavigationChildren (start)
open Incremental.ResidentBase (Image emptyImage)
open Merger.Physical.BridgeCode
variable {α : Type} {addr token : α→ℕ} {tag : Point→ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α}
    {image : Image} {reg : ℕ} {item₁ item₂ : Item α}
    {A' B : Finset ℕ} {base : Rows 4}


open NavigationPartition (packable separated)
open NavigationChildren (RowsAt)
variable {lhs rhs : List Cell} {es_ : List (Item α)}

theorem cell_free
    (res : Resident (externalHeap h cs) p d hd image n ord nav)
    (hit : marker h d=some (.ptr i)) : i∉cells cs := by
  obtain ⟨row,r,read,to_,_,tip⟩ := res.tip.descriptor
  have view := localKept _ (cells cs) _ _ (localKept _ ord _ _ read)
  rw [marker,view,Option.map_some] at hit
  obtain rfl := Word.ptr.inj (to_.symm.trans (Option.some.inj hit))
  rw [←NavigationSpliceRepack.projectedCore] at tip
  obtain ⟨_,rd,_⟩ := LeafPage.Numeric.physical tip
  exact NavigationSpliceRepack.no_alias
    (Finmap.mem_of_lookup_eq_some (spare_kept _ p d hd ord nav _ _ rd))

theorem isolation
    (res : Resident (externalHeap h cs) p d hd image n ord nav)
    (rows : RowsAt h lhs) (other : RowsAt h rhs)
    (on₁ : ∀i∈cells lhs,i∈cells cs) (on₂ : ∀i∈cells rhs,i∈cells cs)
    (outside : ∀i∈cells lhs,i∉cells rhs)
    (safe : A⊆(spare (externalHeap h cs) p d hd ord nav).keys)
    (refs : List.Forall₂ (fun z e => Ref addr (NavigationPublishSplit.available (externalHeap h cs) p d hd ord (More A nav))
      (.tip e) z.descriptor) lhs es_) :
    let B := A∪(cells rhs).toFinset
    B⊆(spare h p d hd ord nav).keys ∧
    Kept (NavigationPublishSplit.available (externalHeap h cs) p d hd ord (More A nav)) (NavigationPublishSplit.available h p d hd ord (More B nav)) ∧
    Forest addr (NavigationPublishSplit.available h p d hd ord (More B nav)) (NavigationChildren.start lhs) (es_.map Page.tip) := by
  let B := A∪(cells rhs).toFinset
  have grow : Preserves (spare (externalHeap h cs) p d hd ord nav) (spare h p d hd ord nav) :=
    use_spare (localKept h (cells cs))
  have off_ (i) (mem : i∈(spare (externalHeap h cs) p d hd ord nav).keys) : i∉cells cs :=
    NavigationSpliceRepack.no_alias (Payload.kept (spare_kept _ p d hd ord nav) mem)
  have keep : Kept (NavigationPublishSplit.available (externalHeap h cs) p d hd ord (More A nav))
      (NavigationPublishSplit.available h p d hd ord (More B nav)) := by
    rw [←protected_project,←protected_project]
    apply NavigationSpliceRepack.projected
    intro i row rd
    rw [mask_lookup] at rd ⊢
    split at rd
    · contradiction
    rename_i away
    have no : i∉B := fun bad => (Finset.mem_union.mp bad).elim away
      (fun mem => off_ i (Finmap.mem_of_lookup_eq_some rd) (on₂ _ (List.mem_toFinset.mp mem)))
    rw [ite_eq_right no];exact grow _ _ rd
  refine ⟨Finset.union_subset (safe.trans (Payload.kept grow)) ?_,keep,?_⟩
  · intro i hi
    have seen := List.mem_toFinset.mp hi
    obtain ⟨out_,off⟩ := separated res i (on₂ _ seen)
    obtain ⟨cell,mem,rfl⟩ := List.mem_map.mp seen
    rw [spare_keys]
    exact Finset.mem_sdiff.mpr ⟨other.live mem,fun bad => by
      simp only [List.mem_toFinset,List.mem_append,List.mem_cons] at bad out_;tauto⟩
  · apply packable addr lhs p d hd ord (More B nav) es_ rows _ (refs.imp (fun _ _ h => h.mono keep))
    intro i hi
    have seen := on₁ _ hi
    obtain ⟨out_,off⟩ := separated res i seen
    have no : i∉B := fun bad => (Finset.mem_union.mp bad).elim (fun mem => off_ i (safe mem) seen)
      (fun mem => outside i hi (List.mem_toFinset.mp mem))
    exact ⟨fun mem => (List.mem_append.mp (show i∈(p::d::hd::nav)++B.toList from mem)).elim out_
      (fun m => no (Finset.mem_toList.mp m)),off⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
