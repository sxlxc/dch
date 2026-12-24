module

public import DCH.Hull.ChartBucketRisePatchPortPair
import Mathlib.Tactic

/-! The spare degree register survives cursor initialization, advancement, restoration and the entire transaction. -/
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

variable {time cap : ℕ}

theorem init_degree (run : (Renew.begin_.code (high 6)).Runs s₁ t₁ time cap) :
    t₁.reg degreeSlot=s₁.reg degreeSlot := by
  let v := (s₁.put (high 4) (s₁.reg (high 0))).put (high 5) .nil
  have ev : Renew.begin_.exec s₁=some (Renew.marked v) := by
    change Renew.mark.exec v=_
    exact Renew.mark_exec v (by simp [v,Store.put])
  rw [PairPage.identical run (Renew.begin_.sound _ ev).1]
  simp [Renew.marked,v,Store.put]

theorem advance_degree (cursor : Cursor c w (.ptr i) s₁) (rd : s₁.heap.lookup i=some row)
    (run : (Renew.advance.code (high 6)).Runs s₁ t₁ time cap) :
    t₁.reg degreeSlot=s₁.reg degreeSlot := by
  let v := s₁.put (high 4) (row 0)
  have ev : Renew.advance.exec s₁=some (Renew.marked v) := by
    have load : (Atom.read (high 4) 0 (high 4) : Atom Renew.width 6).exec s₁=some v := by
      simp [Atom.exec,cursor.current,rd,v,Store.put]
    simp only [Renew.advance,Script.exec,load,Option.bind_some]
    exact Renew.mark_exec v (by simp [v,Store.put,cursor.zero])
  rw [PairPage.identical run (Renew.advance.sound _ ev).1]
  simp [Renew.marked,v,Store.put]

theorem restore_degree (run : (Renew.restore.code (high 6)).Runs s₁ t₁ time cap) (v : Stream.Mem) :
    (v.extend (t₁.extra (R:=Stream.R+5) (K:=8))).reg degreeSlot=s₁.reg degreeSlot := by
  have ev : Renew.restore.exec s₁=some (Renew.restored s₁) := by
    simp [Renew.restore,ops,Script.exec,Atom.exec,Assignment.eval,Renew.restored,Store.put]
  have fresh (i : Fin (Stream.R+5)) : degreeSlot≠Renew.pass i := by
    intro eq
    have same := congrArg Fin.val eq
    change Stream.R+5+0=i.val at same
    omega
  have off (i) : degreeSlot≠Renew.start i := fresh _
  have ne : degreeSlot≠Renew.oldLines := fresh _
  have keep : (v.extend (t₁.extra (R:=Stream.R+5) (K:=8))).reg degreeSlot=t₁.reg degreeSlot := by
    simp [degreeSlot,Store.extend,Store.extra]
  rw [keep,PairPage.identical run (Renew.restore.sound _ ev).1]
  simp [Renew.restored,Store.put,off,ne]

end InPlacePort

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
