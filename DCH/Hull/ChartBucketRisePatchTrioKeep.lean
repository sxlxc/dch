module

public import DCH.Hull.ChartBucketRisePatchTrioRead
import Mathlib.Tactic

/-! Move the aligned child records through both registrations without reading the opposite subtree. -/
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

variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)

variable {head_ peer : ℕ} {top : Finset ℕ} {t_ : Parent}

theorem ExceptMarker.interior
    (keep : Preserves h (masked L head_ k A))
    (phys : Storage k peer slot R) (ptr : marker k R.descriptor=some (.ptr j))
    (clear : ∀i∈h.keys,i∉top∪(R.mask peer).toFinset) :
    ExceptMarker h (masked L head_ (mask k (top∪envelope R peer j)) A) peer := by
  intro i row rd safe
  have now := keep _ _ rd
  have hit : k.lookup i=some row := L.subset _ _ _ _ (mask_keep _ _ _ _ now)
  have free : i∉top∪envelope R peer j := by
    have away := clear i (Finmap.mem_of_lookup_eq_some rd)
    intro bad
    rcases Finset.mem_union.mp bad with bad|bad
    · exact away (Finset.mem_union_left _ bad)
    rcases Finset.mem_insert.mp bad with eq|bad
    · subst i
      exact safe (Option.some.inj ((LeafPage.data hit).symm.trans (entry_blank phys ptr)))
    exact away (Finset.mem_union_right _ bad)
  rw [masked,kept_mask,masked,mask_lookup]
  rw [masked,mask_lookup] at now
  split at now
  · contradiction
  rename_i no
  rw [ite_eq_right no,lookup_mask _ free]
  exact now

include all_
theorem paired_keep
    (prior : Preserves (a.kept (c.page z.1) u.heap) (L.kept head_ v.heap))
    (adjacent : Preserves (a.kept (c.page z.1) u.heap) (R.kept peer v.heap))
    (fresh : ∀i∈v.heap.keys,i∉top)
    (phys : Storage (mask dst.heap frame.keys) peer slot R)
    (ptr : marker (mask dst.heap frame.keys) R.descriptor=some (.ptr mr)) :
    let current := mask (mask dst.heap frame.keys) (top∪envelope R peer mr)
    ExceptMarker (masked a (c.page z.1) u.heap (frame.keys∪images post b))
      (masked L head_ current (images P b')) peer := by
  apply ExceptMarker.interior (held all_ prior).2 phys ptr
  intro i hit bad
  have old := Payload.kept adjacent (Payload.kept (mask_keep _ _) hit)
  rcases Finset.mem_union.mp bad with free|mem
  · exact fresh _ (Payload.kept (R.subset _ _) old) free
  exact off old (List.mem_toFinset.mp mem)

omit all_ in
theorem avoid_peer
    (prior : Preserves (a.kept (c.page z.1) u.heap) (R.kept peer v.heap))
    {y : Child} {idx}
    (seat : Seat post (masked a (c.page z.1) u.heap (frame.keys∪images post b)) fb y idx) :
    post.page y.1≠peer := by
  obtain ⟨_,read,_⟩ := seat.page
  have inside := Payload.kept prior (Finmap.mem_of_lookup_eq_some (mask_keep _ _ _ _ read))
  exact fun eq => off inside (eq.symm ▸ (show peer∈R.mask peer from List.mem_cons_self))

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
