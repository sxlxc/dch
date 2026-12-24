module

public import DCH.Hull.ChartBucketRiseOverflow
public import DCH.Hull.ChartBucketFitRepair
import Mathlib.Tactic

/-! At a full bottom-level page the newly registered terminal causes a
split. Both results are attached to the exact symbolic page stores. -/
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

def divide : Local := NavigationOverflow.program.bank 14

structure Divided (c post : Config) (epoch : Epoch) (fb : Row) (x : Leaf) (z : Parent) (o : Ordering)
    (a : Layout) (r : Splice) (u v : Split.Log.Mem) (slot : ResidentFleet.Slot)
    (A : Finset ℕ) (l h : Side) (j p d hd : ℕ) (ord nav ord' nav' : List ℕ) : Prop where
  outcome : fixed c epoch x z o=.two l h
  first : v.reg 1=.ptr a.descriptor
  second : v.reg 2=.ptr d
  left : v.reg 47=.ptr (c.page z.1)
  right : v.reg 45=.ptr p
  fresh : j∉u.heap.keys
  split_ : NavigationOverflow.Split (Locate.addr post 0) (flags a r epoch) fb post.tag v.heap (c.page z.1)
      a.descriptor a.header p d hd slot.image slot.history ord nav ord' nav'
      (namedSide c l) (namedSide c h) (joined r j) (degree c.exponent)
  twins : Twins (Locate.addr post 0) (flags a r epoch) fb post.tag (a.kept (c.page z.1) u.heap)
      v.heap A (c.page z.1) a.descriptor a.header p d hd slot.image slot.history ord nav ord' nav'
      (namedSide c l) (namedSide c h)
      (NavigationChildren.start ((joined r j).take (degree c.exponent)))
      (NavigationChildren.start ((joined r j).drop (degree c.exponent)))
  exterior : ∀i∈cells (joined r j),i∈(spare (spare v.heap p d hd ord' nav')
    (c.page z.1) a.descriptor a.header ord nav).keys
  ordinary : ord.length≤1+12*((entries c epoch x z o).take (degree c.exponent)).length
  ordinary' : ord'.length≤1+12*((entries c epoch x z o).drop (degree c.exponent)).length
  history : nav.length≤4+6*NavigationTraversal.count (namedSide c l).dir
  history' : nav'.length≤4+6*NavigationTraversal.count (namedSide c h).dir
  size : v.size+a.ordinary.length+a.history.length=u.size+5+ord.length+nav.length+ord'.length+nav'.length
  higher_ : higher v.heap (c.page z.1)=higher u.heap (c.page z.1)
  mark : marker v.heap a.descriptor=marker u.heap a.descriptor

theorem divide_runs (prep : Prepared c post epoch fb x z o a r u)
    (contents : Contains u.heap a (c.page z.1) slot)
    (wired : List.Forall₂ (Wire post (masked a (c.page z.1) u.heap A) fb (flags a r epoch))
      r.descriptors (entries c epoch x z o))
    (safe : A⊆(a.kept (c.page z.1) u.heap).keys)
    (ptr : u.reg 45=.ptr (c.page z.1)) (count : u.reg 26=.scalar ((degree c.exponent:ℕ):ℝ))
    (rightCount : u.reg 48=.scalar ((z.2.arity+1-degree c.exponent:ℕ):ℝ))
    (positive : 0<degree c.exponent) (full : 2*degree c.exponent≤z.2.arity)
    (cached : Cached epoch.tree.extents 1 z) :
    let es := entries c epoch x z o
    ∃v l h j p d hd ol nl or_ nr,divide.Runs u v
        (splitTime a r (degree c.exponent) es (namedSide c l) (namedSide c h)-48)
        (splitSpace u.size (degree c.exponent) es (namedSide c l) (namedSide c h)-2) ∧
      Divided c post epoch fb x z o a r u v slot A l h j p d hd ol nl or_ nr := by
  let s := u.base (R:=49) (K:=14)
  obtain ⟨refs_,bounds⟩ := wire_parts wired
  rw [projected_mask] at refs_ bounds
  have spine := prep.spine
  have held := prep.head
  unfold Contains at contents
  unfold Layout.kept at safe
  rw [prep.children] at contents refs_ bounds spine held safe
  have low : lo c epoch x z o∈entries c epoch x z o := List.mem_append_right _ List.mem_cons_self
  have high : hi c epoch x z o∈entries c epoch x z o :=
    List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨_,_,_,_,low_⟩ := (bounds _ low).indexed _ List.mem_cons_self
  obtain ⟨_,_,_,_,high_⟩ := (bounds _ high).indexed _ List.mem_cons_self
  obtain ⟨l,h,eq⟩ := pair epoch x o full
  obtain ⟨t,j,p,d,hd,ol,nl,or_,nr,sl,sr,out,run,one_,two_,fst,snd,fresh,split_,twins,exterior,
      len,len',lim,lim',size,high_,term⟩ :=
    Rise.overflow_runs (Locate.addr post 0) (flags a r epoch) s (c.page z.1) a.descriptor a.header
      (store c z) (focusAt c z x) (degree c.exponent) (lo c epoch x z o) (hi c epoch x z o) r.one r.two
      r.pre r.current r.rest a.ordinary a.history contents spine prep.prior held ptr prep.cursor prep.first
      prep.second count rightCount positive full prep.length low_ high_ refs_ bounds safe
  change changed c epoch x z o=.two sl sr at out
  rw [named cached,eq] at out
  obtain ⟨rfl,rfl⟩ := BTree.Growth.two.inj out
  have call := NavigationOverflow.program.bank_runs (u.extra (R:=49) (K:=14)) run
  unfold s at call;rw [Store.extend_base] at call
  let v := t.extend (u.extra (R:=49) (K:=14))
  have bank (i : Fin 49) : v.reg (Fin.castAdd 14 i)=t.reg i := by
    simp only [v,Store.extend,Fin.addCases_left]
  refine ⟨v,l,h,j,p,d,hd,ol,nl,or_,nr,?_,eq,(bank 1).trans one_,(bank 2).trans two_,
    (bank 47).trans fst,(bank 45).trans snd,fresh,split_,?_,exterior,len,len',lim,lim',size,high_,term⟩
  · unfold splitTime splitSpace
    apply call.mono
    · unfold entries namedSide
      omega
    · unfold entries namedSide
      rw [show (u.base (R:=49) (K:=14)).size=u.size from rfl]
      omega
  · unfold Layout.kept
    rw [prep.children]
    exact twins

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
