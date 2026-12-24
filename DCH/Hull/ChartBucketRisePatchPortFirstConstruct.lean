module

public import DCH.Hull.ChartBucketRisePatchPortFirstActive
public import DCH.Hull.ChartBucketFitCreate
import Mathlib.Tactic

/-! Carry the writable hierarchy and degree register out of the empty-chart allocator. -/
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

open Feed (construct readFirst)

theorem construct_runs (src : Renew.Mem) (union : src.heap=own ∪ frame)
    (dis : own.Disjoint frame) (old : Archive c own m epoch q fb)
    (empty : epoch.tree.root=.empty) (initial : epoch.tree.fresh=0) (blank : c.pages=∅)
    (logical : Stream.Legal c epoch gone ticket (rep::rs))
    (born : Stream.Input c q fb ticket (src.reg (high 0)) (rep::rs)) :
    ∃dst post b a,construct.Runs src dst 41435 (src.size+86) ∧
      Feed.Staged c post m b epoch fb q frame [rep] src dst (initialRoot epoch rep) a ∧
      dst.reg degreeSlot=src.reg degreeSlot ∧
      Endpoint post b dst.heap frame (Stream.inserted post epoch [rep]) fb q (dst.reg (high 2)) := by
  obtain ⟨z,row,arg,rd,⟨i,j,lo,hi,lower,upper⟩,_⟩ := born
  have wide : Archive c src.heap m epoch (q ∪ frame) fb := by rw [union];exact First.attach old dis
  have previous_ : Preserves frame src.heap := by rw [union];exact First.recover dis
  have read := wide.reads _ _ (First.retain q frame _ _ rd)
  let w := (src.put (Renew.low 1) (.ptr i)).put (Renew.low 15) (.ptr j)
  have init : readFirst.exec src=some w := by
    simp [readFirst,ops,Script.exec,Atom.exec,Store.put,arg,read,lo,hi,w]
  let s := RegisterMap.gather Feed.ports w
  have lo_ : w.reg (Renew.low 1)=.ptr i := by simp [w,Store.put]
  have hi_ : w.reg (Renew.low 15)=.ptr j := by simp [w,Store.put]
  obtain ⟨v,post,b,a,run,ptr,state,cont,live,cost,previous⟩ := first_masked (A:=frame.keys)
    s wide empty blank logical lo_ hi_ lower upper (First.retain _ _)
      (by rw [Finmap.keys_union];exact Finset.subset_union_right)
      (fun i hi => dis i (Payload.kept old.reads hi))
  let u := RegisterMap.store Feed.ports w.reg v
  have build : (RegisterMap.program First.program Feed.ports).Runs w u 41425 (src.size+86) := by
    have call := RegisterMap.runs First.program Feed.ports w.reg run
    unfold s at call
    rw [RegisterMap.store_gather] at call
    exact call
  have in_ (j) : u.reg (Renew.low j)=v.reg j := RegisterMap.inside Feed.ports w.reg v.reg j
  have out (j) : u.reg (high j)=src.reg (high j) := by
    have eq : u.reg (high j)=w.reg (high j) := by
      apply RegisterMap.outside
      intro k h
      have ne := congrArg Fin.val h
      change PageKeyMachine.Width+k.val=PageKeyMachine.Width+65+j.val at ne
      omega
    rw [eq];simp [w,Store.put]
  let dst := (u.put (high 1) (u.reg (Renew.low 0))).put (high 2) (u.reg (Renew.low 1))
  have last : Feed.save.exec u=some dst := by simp [Feed.save,ops,Script.exec,Atom.exec,Assignment.eval,dst,Store.put]
  have all_ := Routine.seq_runs (high 6) (readFirst.sound (high 6) init).1
    (Routine.seq_runs (high 6) build (Feed.save.sound (high 6) last).1)
  have size : u.size≤src.size+86 := build.output_size
  have side : dst.reg (high 2)=v.reg 1 := by simp [dst,Store.put,in_]
  have current_ := cont.logical _ _ _ _ logical
  have valid := first_checked empty current_ live
  have cleared := first_clear (s:=s) wide empty blank logical lo_ hi_ lower upper
    (First.retain _ _) run ptr state previous
  have start : Framed post b dst.heap frame (Stream.inserted post epoch [rep]) fb q
      (initialRoot epoch rep) a (dst.reg (high 2)) := by
    rw [side]
    exact ⟨fun _ _ rd => previous _ _ (previous_ _ _ rd),state⟩
  have deg : u.reg degreeSlot=w.reg degreeSlot := by
    apply RegisterMap.outside
    exact fun j eq => aux_key j eq.symm
  exact ⟨dst,post,b,a,all_.mono (by decide) (by omega),
    ⟨start,valid,cont,by simp [dst,Store.put,in_,ptr],
      ⟨by simp [dst,Store.put,out],by simp [dst,Store.put,out]⟩,cost,Retained.of_kept wide.index previous⟩,
    by simp [dst,Store.put,deg,w],Endpoint.initial start valid cleared (first_active empty initial current_ live)⟩
end InPlacePort

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
