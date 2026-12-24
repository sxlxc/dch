module

public import DCH.Hull.ChartBucketRisePatchPortCall
import Mathlib.Tactic

/-! Derive every intermediate logical catalog from the command's input plan. Only a pure no-overflow test remains. -/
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

def Allows (c : Config) (epoch : Epoch) : List Leaf → Prop
  | [] => True
  | x::xs => Fits c epoch x ∧ Allows c (Split.inserted c epoch x) xs

def Current (c : Config) (epoch : Epoch) := ∀xs,Packet.Current c (interim c epoch xs)

theorem Current.initial (large : 256≤c.exponent) (logical : Stream.Legal c epoch gone ticket rs) :
    Current c epoch := prefix_current logical large

theorem Current.more (old : Current c epoch) (x : Leaf) :
    Current c (Split.inserted c epoch x) := fun xs => old (x::xs)

theorem Current.transfer (old : Current c epoch) (cont : Buckets.Continuation c post q q fb) :
    Current post epoch := by
  intro xs
  have eq : interim post epoch xs=interim c epoch xs := by
    unfold interim;rw [cont.point,cont.tag,cont.exponent]
  rw [eq];exact Rise.current cont (old xs)

theorem transfer_bottom (cont : Buckets.Continuation c post q q fb) :
    bottom post x height nodeX=bottom c x height nodeX := by
  induction height with
  | zero => rfl
  | succ n ih =>
    rw [bottom,bottom,cont.tag];exact ih

theorem transfer_fits (cont : Buckets.Continuation c post q q fb) (room : Fits c epoch x) :
    Fits post epoch x := by
  intro k t h
  have same : order post x (k+1) t=order c x (k+1) t := by
    unfold order tree;rw [cont.tag]
  rw [same,transfer_bottom cont,cont.exponent]
  exact room _ _ h

theorem Allows.transfer (room : Allows c epoch xs) (cont : Buckets.Continuation c post q q fb) :
    Allows post epoch xs := by
  induction xs generalizing epoch with
  | nil => trivial
  | cons x xs ih =>
    rw [Allows] at room ⊢
    rw [sameInserted cont]
    exact ⟨transfer_fits cont room.1,ih room.2⟩

theorem Allows.cons (room : Allows c epoch (endpoints (rep::rs))) :
    Fits c epoch rep.lo ∧ Fits c (Split.inserted c epoch rep.lo) rep.hi ∧
      Allows c (Feed.next c epoch rep) (endpoints rs) := room

/-- The end state keeps all fields needed by the remaining reports. -/
structure Progress (c post : Config) (m b : Fleet) (epoch out : Epoch) (fb : Row)
    (q frame : Rows 6) (s t : Renew.Mem) (cur : Word) : Prop where
  state : Endpoint post b t.heap frame out fb q (t.reg (high 2))
  resume : Buckets.Continuation c post q q fb
  cursor : Cursor post (t.reg (high 2)) cur t
  pins : Pins s t
  degree_ : t.reg degreeSlot=s.reg degreeSlot
  assets : post.potential b out≤c.potential m epoch
  descriptors : Retained c s.heap t.heap
  previous : ∀i,c.active i → post.active i ∧ post.page i=c.page i ∧
      post.registry.nodes.address (.head i)=c.registry.nodes.address (.head i)

theorem Progress.trans {u₁ : Renew.Mem} {out' : Epoch} {cur' : Word}
    (one : Progress c post m b epoch out fb q frame s₁ t₁ cur)
    (two : Progress post P b b' out out' fb q frame t₁ u₁ cur') :
    Progress c P m b' epoch out' fb q frame s₁ u₁ cur' := by
  refine ⟨two.state,one.resume.trans two.resume,two.cursor,one.pins.trans two.pins,
    two.degree_.trans one.degree_,two.assets.trans one.assets,
    one.descriptors.trans one.resume two.descriptors,?_⟩
  intro i live
  obtain ⟨mid,old,prev⟩ := one.previous _ live
  obtain ⟨now,here,ptr⟩ := two.previous _ mid
  exact ⟨now,here.trans old,ptr.trans prev⟩

end InPlacePort

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
