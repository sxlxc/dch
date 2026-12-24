module

public import DCH.Hull.ChartBucketRisePatchPortRoom
import Mathlib.Tactic

/-! The fitting condition and the new arity follow from the same initial endpoint count. The subsequent transaction only changes bucket data. -/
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

theorem width_batch (root_ : epoch.tree.root=.live 1 z)
    (room : z.2.arity+xs.length≤2*degree c.exponent) :
    ∃y : Parent,(interim c epoch xs).tree.root=.live 1 y ∧
      y.2.arity≤z.2.arity+xs.length := by
  induction xs generalizing epoch z with
  | nil => exact ⟨z,root_,le_rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at room
    obtain ⟨y,after,width_⟩ := width_after c x root_ (by omega)
    obtain ⟨last,root',cap⟩ := ih after (by omega)
    exact ⟨last,root',by rw [List.length_cons];omega⟩

theorem actual_root (c : Config) (epoch : Epoch) (gone : List ℕ) (ticket : Point→ℕ)
    (rs : List Sentinels.Symbolic.Report) :
    (Stream.actual c epoch gone ticket rs).tree.root=(Stream.inserted c epoch rs).tree.root := by
  rw [←Stream.actual_eq,Payload.tree]

theorem room_cold (empty : epoch.tree.root=.empty)
    (logical : Stream.Legal c epoch gone ticket (rep::rs))
    (room : 2*(rep::rs).length≤2*degree c.exponent) :
    Renew.JournalAdapter.InPlace.Unified.Accepts c epoch (rep::rs) ∧
    ∃y : Parent,(Stream.actual c epoch gone ticket (rep::rs)).tree.root=.live 1 y ∧
      y.2.arity≤2*(rep::rs).length := by
  have start : (Feed.next c epoch rep).tree.root=.live 1 (initialRoot epoch rep) := by
    change (Stream.inserted c epoch [rep]).tree.root=_
    rw [First.head_eq empty logical];rfl
  have limit : (initialRoot epoch rep).2.arity+(endpoints rs).length≤2*degree c.exponent := by
    rw [count_endpoints]
    change 2+2*rs.length≤_
    rw [List.length_cons] at room
    omega
  obtain ⟨y,head,width_⟩ := width_batch start limit
  rw [Renew.JournalAdapter.InPlace.Unified.Accepts,ite_eq_left empty,actual_root]
  refine ⟨⟨_,_,rfl,allows_flat start limit⟩,y,head,?_⟩
  rw [count_endpoints] at width_
  change y.2.arity≤2+2*rs.length at width_
  rw [List.length_cons];omega

theorem room_warm (root_ : epoch.tree.root=.live 1 z)
    (room : z.2.arity+2*rs.length≤2*degree c.exponent) (gone : List ℕ) (ticket : Point→ℕ) :
    Renew.JournalAdapter.InPlace.Unified.Accepts c epoch rs ∧
    ∃y : Parent,(Stream.actual c epoch gone ticket rs).tree.root=.live 1 y ∧
      y.2.arity≤z.2.arity+2*rs.length := by
  have live : epoch.tree.root≠.empty := by rw [root_];simp
  rw [Renew.JournalAdapter.InPlace.Unified.Accepts,ite_eq_right live,actual_root,←count_endpoints]
  rw [←count_endpoints] at room
  exact ⟨allows_flat root_ room,width_batch root_ room⟩

end InPlacePort

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
