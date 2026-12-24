module

public import DCH.Hull.ChartBucketRisePatchFitNodes
import Mathlib.Tactic

/-! Extent updates on a successful insertion have support only along the selected branch and the new leaf. -/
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

open Carry (grow growth)

open Sentinels.Symbolic (nodes powers)
variable {α : Type} {g₀ g₁ : ℕ → Sentinels.Symbolic.Site} {tX : Tier n} {yT : Tier (height+1)}
    {ok_ pred_ : Tier n → Prop} {qX : Sentinels.Symbolic.Page (Tier n)}
namespace SymbolicPath

def writesAt (c : Config) (epoch : Epoch) (x : Leaf) (j n : ℕ) (t : Tier (n+1)) :=
  Sentinels.Symbolic.publish epoch.tree.extents
    (grow c x epoch.tree.fresh j (n+1) t).ret.writes

structure Updated (c : Config) (epoch : Epoch) (x : Leaf) (n : ℕ) (t y : Tier (n+1)) : Prop where
  single : Single c epoch x n t y
  names : (nodes (n+1) y).Perm ((epoch.tree.fresh+1)::nodes (n+1) t)
  valid : ∀j,Cached (writesAt c epoch x j n t) (n+1) y
  fixed : ∀j,∀i∉nodes (n+1) t,i≠epoch.tree.fresh+1 → writesAt c epoch x j n t i=epoch.tree.extents i

theorem bottom_updated (checked : Checked c epoch z) (active : c.active z.1)
    (room : z.2.arity<2*degree c.exponent) (fit_ : fixed c epoch x z o=.one l)
    (dec : order c x 1 z=o) (miss : o≠.eq) :
    Updated c epoch x 0 z (z.1,l) := by
  have first_ : Single c epoch x 0 z (z.1,l) := by
    intro j
    unfold growth grow
    rw [local_batch j dec miss,fit_]
    rfl
  have target : ∀j,writesAt c epoch x j 0 z=(stamped (terminal epoch x) (z.1,l)).tree.extents := by
    intro j
    have run := local_writes (epoch:=epoch) j dec miss
    have chosen := first_ j
    unfold growth grow at chosen
    dsimp only at run
    rw [chosen] at run
    have prev := (retrace (powers c.tag) x checked.members []).1.2.2
    have ne : (site c x z).entry.data.1≠epoch.tree.fresh+1 := Nat.ne_of_lt (Nat.lt_succ_of_le prev)
    unfold writesAt grow
    rw [run,Sentinels.Symbolic.writeRoots,Sentinels.Symbolic.publish,terminal_updates checked.cached ne]
    rfl
  have good := bumped (post:=c) checked active room fit_ (fun _ h => .inl h)
  refine ⟨first_,bottom_nodes checked room fit_,fun j => by rw [target];exact good.cached,?_⟩
  intro j i hi ne
  have away : i≠z.1 := fun e => hi (e ▸ List.mem_cons_self)
  rw [target]
  change Function.update (terminal epoch x).tree.extents z.1 _ i=_
  rw [Function.update_of_ne away]
  change Function.update epoch.tree.extents (epoch.tree.fresh+1) _ i=_
  rw [Function.update_of_ne ne]

theorem parent_writes {yT' : Tier (height+2)} (step : Single c epoch x (height+1) parent yT')
    (j : ℕ) :
    writesAt c epoch x j (height+1) parent=
      Function.update (writesAt c epoch x parent.1 height (Carry.child c x (height+1) parent))
        yT'.1 (Sentinels.Symbolic.self (height+2) yT') := by
  have shape : (grow c x epoch.tree.fresh j (height+2) parent).ret.writes=
      Sentinels.Symbolic.writeRoots (height+2) (growth c x epoch.tree.fresh j (height+2) parent).result
        (grow c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)).ret.writes := by
    unfold growth grow
    rw [Sentinels.Symbolic.growWrites]
    rfl
  unfold writesAt
  rw [shape,step]
  rfl

end SymbolicPath

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
