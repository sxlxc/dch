module

public import DCH.Hull.ChartBucketRisePatchPortFirstMarker
import Mathlib.Tactic

/-! The first root's terminal does not alias a surviving caller row. The execution remains unique when any one zero-tagged row is hidden from all key reads. -/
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

open Perturb Filter
namespace InPlacePort
open Renew (Cursor high)
open Feed (Pins)
local notation "κ" => Renew.low
local notation "ξ" => NavigationRoute.port

variable {N M : ℕ} {s₀ t₀ : Renew.Mem} {row : Batch.Cell}
    {s₁ t₁ : Renew.Mem} {cur : Word}

open Sentinels.Symbolic (endpoints)
variable {rs : List Sentinels.Symbolic.Report} {rep : Sentinels.Symbolic.Report} {ticket : Point→ℕ}
    {gone : List ℕ} {xs : List Leaf}

theorem first_clear {time cap : ℕ}
    (old : Archive c s.heap m epoch q fb)
    (empty : epoch.tree.root=.empty) (blank : c.pages=∅)
    (logical : Stream.Legal c epoch gone ticket (rep::rs)) (lo : s.reg 1=.ptr i) (hi : s.reg 15=.ptr j)
    (lower : SideAt fb c.tag source i (.key (Key.named c.tag rep.lo)))
    (upper : SideAt fb c.tag source j (.key (Key.named c.tag rep.hi)))
    (keyRead : Preserves source q)
    (run : First.program.Runs s t time cap) (root_ : t.reg 0=post.root)
    (start : Flat.Ready post b (mask t.heap A) (Stream.inserted post epoch [rep]) fb source
      (initialRoot epoch rep) a (t.reg 1)) (before : Preserves s.heap t.heap) :
    ∀i,marker (mask t.heap A) a.descriptor=some (.ptr i) → i∉source.keys := by
  obtain ⟨desc,k,tag,h₁,_,zero⟩ := mark_read start.contents
  intro u hit mem
  obtain rfl := Word.ptr.inj (Option.some.inj (tag.symm.trans hit))
  have read : Preserves source t.heap := fun _ _ rd => before _ _ (old.reads _ _ (keyRead _ _ rd))
  have seen : {k}⊆q.keys := Finset.singleton_subset_iff.mpr (Payload.kept keyRead mem)
  obtain ⟨v,g,n,d,replay,ptr,fin,_⟩ := first_masked s old empty blank logical lo hi
    (opaque_side lower read zero) (opaque_side upper read zero)
    (fun _ _ rd => keyRead _ _ (mask_keep _ _ _ _ rd)) seen
    (by rw [mask_keys];exact fun _ h => (Finset.mem_sdiff.mp h).2)
  obtain rfl := PairPage.identical run replay
  have eq := Word.ptr.inj ((root_.trans start.ptr).symm.trans (ptr.trans fin.ptr))
  obtain ⟨other,l,_,h₂,off,_⟩ := mark_read fin.contents
  rw [eq] at desc
  have same := Up.descriptor desc other
  rw [same] at h₁
  obtain rfl := Word.ptr.inj (Option.some.inj (h₁.symm.trans h₂))
  exact off (Finset.mem_singleton_self _)

end InPlacePort

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
