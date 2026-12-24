module

public import DCH.Hull.ChartBucketRiseParent
import Mathlib.Tactic

/-! Link the sibling and new top in one execution. The new top
takes its actual operands from the two resident addresses returned
by the split, and the registry supplies both fresh owner backlinks. -/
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


def link : Local := .seq 62 sibling parent

/-- Allocation names returned by one root split. -/
structure Names where
  installed : Config
  fleet : Fleet
  first : Rows 6
  second : Rows 6
  page : ℕ
  desc : ℕ
  header : ℕ
  spine : List Cell
  ord : List ℕ
  nav : List ℕ
  low : ℕ
  high : ℕ

structure Linked (c post : Config) (m b : Fleet) (src dst : Split.Log.Mem) (epoch : Epoch)
    (z : Parent) (l k' : Side) (p hd hd' : ℕ) (f : Named→ℕ) (fb : Row) (A : Finset ℕ) (a : Names) : Prop where
  add : NewPage c a.installed m a.fleet src.heap a.first epoch (epoch.tree.fresh+2) p hd'
  top : Fork a.installed post a.fleet b a.first a.second dst.heap epoch epoch.tree.fresh
    a.page a.desc a.header (pointers c epoch p) (offsets z a.low a.high)
    (branch c (z.1,l)) (branch c (epoch.tree.fresh+2,k')) fb c.tag a.spine a.ord a.nav A
  left : Operand c (mask dst.heap A) fb f (pointers c epoch p) (branch c (z.1,l)) hd a.low
  right : Operand c (mask dst.heap A) fb f (pointers c epoch p) (branch c (epoch.tree.fresh+2,k')) hd' a.high
  root_ : dst.reg 0=.ptr a.page
  first : dst.reg 47=.ptr (c.page z.1)
  second : dst.reg 48=.ptr p
  live : A⊆a.first.keys
  earlier : z.1<epoch.tree.fresh

theorem link_runs (st : Stage c post epoch fb x z o a r u b source q)
    (made : Divided c post epoch fb x z o a r u v (b (c.page z.1)) A l k' j p d hd ord nav ord' nav')
    (inside : A⊆(a.kept (c.page z.1) u.heap).keys)
    (tip : ∀i,marker u.heap a.descriptor=some (.ptr i) → i∉A)
    (unused : ¬post.active (epoch.tree.fresh+2)) (reserve : ¬post.active epoch.tree.fresh)
    (earlier : z.1<epoch.tree.fresh) :
    ∃dst P b' names,link.Runs v dst 41175 (v.size+68) ∧
      Linked post P b b' v dst epoch z l k' p a.header hd (flags a r epoch) fb A names := by
  obtain ⟨lo,hi,one,two⟩ := made.operands inside tip st earlier
  obtain ⟨src,first,m',register,add,ptr,ptr',back,back'⟩ := sibling_runs st made unused
  have left := one.move (add.projected A)
  have right := two.move (add.projected A)
  have unused' : ¬first.active epoch.tree.fresh := by
    intro hit
    exact reserve (((add.growth.active _).mp hit).resolve_left (by omega))
  have live : A⊆src.heap.keys := by
    intro i mem
    have prev := Payload.kept made.full (inside mem)
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp prev
    exact Finmap.mem_of_lookup_eq_some ((add.same _ prev
      (fun eq => (made.safe inside).2.1 (eq ▸ mem))).trans rd)
  have addr : pointers post epoch p (branch post (z.1,l))=c.page z.1 := by
    change Function.update post.page (epoch.tree.fresh+2) p z.1=_
    rw [Function.update_of_ne (show z.1≠epoch.tree.fresh+2 by omega),st.g.address _ st.active]
  have addr' : pointers post epoch p (branch post (epoch.tree.fresh+2,k'))=p := Function.update_self ..
  have leftBound := left.bound.changeSlot (next:=offsets z lo hi)
    (by exact (ite_eq_left (show z.1=z.1 from rfl)).symm)
  have rightBound := right.bound.changeSlot (next:=offsets z lo hi)
    (by exact (ite_eq_right (show epoch.tree.fresh+2≠z.1 by omega)).symm)
  rw [←add.growth.tag] at leftBound rightBound
  obtain ⟨dst,P,b',mid,top,d',hd',cs,ol,nl,call,fork,root_,first_,second_⟩ :=
    parent_runs (src:=src) add.detached unused' leftBound rightBound live
      (ptr.trans (congrArg Word.ptr addr.symm)) (ptr'.trans (congrArg Word.ptr addr'.symm))
  rw [add.growth.tag] at fork
  let names : Names := ⟨first,m',src.heap,mid,top,d',hd',cs,ol,nl,lo,hi⟩
  have keep := NavigationSpliceRepack.projected (NavigationSpliceRepack.hide fork.save A.toList)
  have all_ := Routine.seq_runs 62 register call
  have size := register.output_size
  rw [←st.g.address _ st.active] at back
  exact ⟨dst,P,b',names,all_.mono (by decide) (by omega),
    ⟨add,fork,left.move keep,right.move keep,root_,first_.trans back,second_.trans back',live,earlier⟩⟩

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
