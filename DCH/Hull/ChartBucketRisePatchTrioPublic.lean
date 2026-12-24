module

public import DCH.Hull.ChartBucketRisePatchEndpoint
import Mathlib.Tactic

/-! Recover the fresh root word by replaying the deterministic two-read return script on the published split. -/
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

/-- A pair of reachable reads suffices to resume a subsequent journal command. -/
def RootPort (c : Config) (m : Fleet) (h : Rows 6) (w : Word) :=
  ∃p∈c.pages,c.root=.ptr p ∧ ∃row,h.lookup (m p).header=some row ∧ row 3=w

theorem RootPort.transport
    (prior : RootPort c m h w)
    (step : c.step h k m b db) : RootPort c b k w := by
  obtain ⟨p,mem,eq,row,rd,ptr⟩ := prior
  obtain ⟨new,hit,_⟩ := (step.joint.fleet.slots _ mem).header
  have kept := step.extents _ mem
  rw [step.headers] at hit
  rw [hit,rd] at kept
  refine ⟨p,mem,eq,new,?_,(congrArg Prod.fst (Option.some.inj kept)).trans ptr⟩
  rw [step.headers];exact hit

include all_
theorem root_port {time cap : ℕ}
    (cached : Cached epoch.tree.extents 1 z) (full : 2*degree c.exponent≤z.2.arity)
    (pos : 0<degree c.exponent) (run : returnSide.Runs dst after_ time cap) :
    RootPort P b' (mask after_.heap frame.keys) (after_.reg 1) := by
  obtain ⟨side,_,_,data,old,_⟩ := all_.archive cached full pos
  have high := all_.ln.root_.trans (congrArg Word.ptr all_.ln.main.1.symm)
  obtain ⟨t,call,eq,_,tag⟩ := returnSide_runs old.index data.active.1 data.base high
  have replay := (PairPage.returnSide.code 0).bank_runs (dst.extra (R:=47) (K:=16)) call
  rw [Store.extend_base] at replay
  rw [PairPage.identical run replay]
  rw [show (t.extend (dst.extra (R:=47) (K:=16))).heap=dst.heap from eq,
    show (t.extend (dst.extra (R:=47) (K:=16))).reg 1=.ptr side from
      (Flat.low t (dst.extra (R:=47) (K:=16)) 1).trans tag]
  obtain ⟨_,hit,ptr⟩ := data.base
  obtain ⟨v,read,rfl⟩ := LeafPage.Numeric.physical hit
  exact ⟨_,old.index.joint.allocated _ data.active.1,all_.root_,v,mask_keep _ _ _ _ read,ptr⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
