module

public import DCH.Hull.ChartBucketRiseInstalled
import Mathlib.Tactic

/-! Use the actual split point to distribute the terminal table and
verify the two-level hierarchy on the caller's local heap. -/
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

variable {names : Names}

namespace Installed
variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)
include all_


theorem upper (cached : Cached epoch.tree.extents 1 z)
    (full : 2*degree c.exponent≤z.2.arity) (pos : 0<degree c.exponent) :
    ∃s lo hi,Upper P b' (mask (mask dst.heap frame.keys) (images P b')) fb epoch.tree.fresh
      (z.1,l) (epoch.tree.fresh+2,k') (flags a r epoch) (offsets z names.low names.high) s lo hi := by
  have st := all_.st
  have rows := move (all_.guarded.ready j).1 all_.view
  have active := (st.g.active _).mpr (Or.inr st.active)
  have page := st.g.address _ st.active
  have head : a.header=(b (post.page z.1)).header := by rw [page];exact st.header
  have safe := all_.made.safe all_.inside
  rw [←page] at safe
  rw [mask_union,all_.ln.images]
  apply all_.ln.upper _ _ active head all_.back ⟨safe.1.1,safe.2.1⟩
  · intro e he
    rw [(items st.g.tag cached full pos st.prep.length all_.made.outcome z.1).1] at he
    obtain ⟨_,_,y,rfl,seat,_⟩ := aligned rows (List.mem_of_mem_take he)
    have same : flags a r epoch (PairPage.item post y).data =
        Function.update a.slot (epoch.tree.fresh+1) r.loc y.1 := by
      change (if y.1=epoch.tree.fresh+1 then r.loc else a.slot y.1)=_
      by_cases eq : y.1=epoch.tree.fresh+1 <;> simp [eq]
    exact ⟨y,rfl,by rw [same];exact seat⟩
  · intro e he
    rw [(items st.g.tag cached full pos st.prep.length all_.made.outcome (epoch.tree.fresh+2)).2] at he
    obtain ⟨_,_,y,rfl,seat,_⟩ := aligned rows (List.mem_of_mem_drop he)
    have same : flags a r epoch (PairPage.item post y).data =
        Function.update a.slot (epoch.tree.fresh+1) r.loc y.1 := by
      change (if y.1=epoch.tree.fresh+1 then r.loc else a.slot y.1)=_
      by_cases eq : y.1=epoch.tree.fresh+1 <;> simp [eq]
    exact ⟨y,rfl,by rw [same];exact seat⟩

theorem root_ : P.root=.ptr (P.page epoch.tree.fresh) := by
  rw [all_.ln.main.1]
  have eq := congrArg Config.root all_.ln.top.new_.config
  exact eq

theorem live (i) : P.active i ↔ i=epoch.tree.fresh ∨ i=epoch.tree.fresh+2 ∨ post.active i :=
  all_.ln.active i

theorem full (cached : Cached epoch.tree.extents 1 z)
    (full : 2*degree c.exponent≤z.2.arity) (pos : 0<degree c.exponent) :
    let own := mask dst.heap frame.keys
    let next : Epoch := {epoch with tree := target epoch z x l k'}
    ∃s lo hi,Upper P b' (mask own (images P b')) fb epoch.tree.fresh
        (z.1,l) (epoch.tree.fresh+2,k') (flags a r epoch) (offsets z names.low names.high) s lo hi ∧
      At P own b' next ∧ Stream.Stable P own b' next fb (.ptr s) := by
  let own := mask dst.heap frame.keys
  let next : Epoch := {epoch with tree := target epoch z x l k'}
  have off := all_.detached
  have safe := closed off.joint all_.public_
  obtain ⟨s,lo,hi,data⟩ := all_.upper cached full pos
  have route : Routing P (mask own (images P b')) b' next := data.routing safe all_.root_ rfl
  have stable : Stream.Stable P (mask own (images P b')) b' next fb (.ptr s) := data.stable safe rfl
  obtain ⟨rows,dir,keep,area⟩ := route.rows
  obtain ⟨k,index,save,away⟩ := stable.footprint
  obtain ⟨_,joint,aligned,valid,distinct,limit⟩ := off
  exact ⟨s,lo,hi,data,⟨⟨⟨rows,dir,fun _ _ rd => NavigationSpliceRepack.projected
    (mask_keep _ _) _ _ (keep _ _ rd),area⟩,route.active⟩,joint,aligned,valid,distinct,limit⟩,
    k,index,fun _ _ rd => mask_keep _ _ _ _ (save _ _ rd),away⟩

end Installed
end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
