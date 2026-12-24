module

public import DCH.Hull.ChartBucketRisePatchTicketTail
import Mathlib.Tactic

/-! External erasure leaves the same endpoint hierarchy editable, including marked pages and their projected search data. -/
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

variable {N M : ℕ} {rs : List Sentinels.Symbolic.Report} {ticket : Point→ℕ}
    {ids : Finset ℕ} {layout_ : ℕ→Layout} {marks : ℕ→ℕ}
    {before : Seek.Full} {extra : Fin 16→Word} {dst' : Up.Wide}
local notation "ξ" => NavigationRoute.port
open Perturb Filter

open NavigationSpliceRepack (hide)

variable {nextFrame : Rows 6}

theorem Endpoint.discard (old : Endpoint c m h frame epoch fb q w)
    (step : c.step (mask h frame.keys) (mask k frame.keys) m b (Buckets.discard c epoch i).db)
    (reason : epoch.db.links.canonical.owner i=none ∨
      ∀u,¬(Buckets.discard c epoch i).db.links.dirty u)
    (keep : Preserves frame k) :
    Endpoint c b k frame (Buckets.discard c epoch i) fb q w := by
  obtain ⟨result,_⟩ := old.archive.discard reason step
  obtain ⟨now,preserve⟩ := widen result
  have facts := Buckets.discard_facts old.archive.index reason
  refine ⟨keep,now,Split.stable old.stable step rfl,fun _ _ rd => preserve _ _ (old.payload _ _ rd),
    fun j hi => old.keys_ j (facts.canonical j hi),?_,?_⟩
  · obtain ⟨p,mem,eq,row,rd,ptr⟩ := old.edge
    obtain ⟨new,hit,_⟩ := (step.joint.fleet.slots _ mem).header
    have kept := step.extents _ mem
    rw [step.headers] at hit
    rw [hit,rd] at kept
    refine ⟨p,mem,eq,new,?_,(congrArg Prod.fst (Option.some.inj kept)).trans ptr⟩
    rw [step.headers];exact hit
  obtain ⟨n,t,addresses,directories,pins,tree_,cover⟩ := old.pages
  exact ⟨n,t,addresses,directories,pins,(tree_.renew (e':=c.extra) (out:=Buckets.discard c epoch i)
    old.archive step (cover.housed tree_.ready.layers) old.payload rfl).1,cover⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
