module

public import DCH.Hull.ChartBucketRisePatchCascadePrepare
import Mathlib.Tactic

/-! An overflowing ancestor repacks its two half pages, with writable footprints and bounds for another parent update. -/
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

open Patch (Shell Ports Mutation Foot Pin)
open HierarchySeekMachine.Headers (Managed)
open HierarchySeekMachine (frameRow)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept)
open Carry (location)
open scoped Classical

variable {f_ : Shell} {pin_ pin' : Ports} {A' R₀ : Finset ℕ} {stack : List Record}
    {ptr tail : Word} {base heap : Rows 4} {cursor : Word}
    {src_ : Item ℕ → Ports → ℕ → Prop} {slots : ℕ→ℕ} {elem : Item ℕ}

local notation "paths" => Seek.frames

variable {trash : List ℕ} {frame_ : Record}

open Carry (key growth grow fixPage cost)
variable {child_ : Tier (height+1)} {first : ℕ}

variable {changed_ remaining above : Finset ℕ}

open Merger.Physical.BridgeCode (set assign)
open HierarchySeekMachine (flagWord)
variable {n₀ : ℕ} {origin updated : Tier (n₀+1)} {finalTree : Tier (height+1)}

variable {final_ : Finset ℕ} {marker_ : ℕ}

variable {before mid afterW : Seek.Full} {extra : Fin 16→Word} {ids : Finset ℕ} {layout_ : ℕ→Layout}
local notation "ξ" => NavigationRoute.port
open Registry.Native (fresh fresh_free)

open NavigationPublishSplit (Published available)
open NavigationSpliceRepack (localized projectedCore hide projected no_alias)
open NavigationChildren (start)
open PageEditMachine (Ref)

variable {cut : Finset ℕ}

variable {N M : ℕ}

variable {stop dst' : Up.Wide}

variable {barrier slice : Finset ℕ}


namespace Cascade
variable {lhs rhs : Tier (height+1)} {de : ℕ}
open Carry (Args)
open NavigationOverflow (sequence newCells)
open NavigationRepairFocus (prior following)
local notation "Entries" => Sentinels.Symbolic.RecordKeys.Store ℕ


variable {st : Entries} {site_ : Carry.Focus} {low high : Element} {ls rs : List Cell}
  {cell : Cell} {depth : ℕ}

def tokens (a : Layout) (p : ℕ) (h : Rows 6) (A : Finset ℕ) :=
  Carry.slot (Arena.project (masked a p h A))

structure DividedParent (c : Config) (fb : Row) (u v : Split.Log.Mem) (p : ℕ)
    (a : Layout) (slot_ : ResidentFleet.Slot) (A : Finset ℕ)
    (st : Entries) (site_ : Carry.Focus) (low high : Element) (d de : ℕ)
    (ls : List Cell) (cell : Cell) (rs : List Cell)
    (sl sr : Entries) (j q e hdr : ℕ) (ol nl or_ nr : List ℕ) : Prop where
  outcome : (st.repair (degree c.exponent) site_ (.two low high)).ret=.two sl sr
  first_ : v.reg 1=.ptr a.descriptor
  second_ : v.reg 2=.ptr e
  left_ : v.reg 47=.ptr p
  right_ : v.reg 45=.ptr q
  fresh : j∉u.heap.keys
  split_ : NavigationOverflow.Split id (tokens a p u.heap A) fb c.tag v.heap p a.descriptor a.header
      q e hdr slot_.image slot_.history ol nl or_ nr sl sr (newCells ls cell rs d de j) (degree c.exponent)
  twins : Twins id (tokens a p u.heap A) fb c.tag (a.kept p u.heap) v.heap A p a.descriptor a.header
      q e hdr slot_.image slot_.history ol nl or_ nr sl sr
      (NavigationChildren.start ((newCells ls cell rs d de j).take (degree c.exponent)))
      (NavigationChildren.start ((newCells ls cell rs d de j).drop (degree c.exponent)))
  exterior : ∀i∈cells (newCells ls cell rs d de j),i∈(spare (spare v.heap q e hdr or_ nr)
    p a.descriptor a.header ol nl).keys
  ordinary : ol.length≤1+12*((sequence site_ low high).take (degree c.exponent)).length
  ordinary' : or_.length≤1+12*((sequence site_ low high).drop (degree c.exponent)).length
  history : nl.length≤4+6*NavigationTraversal.count sl.dir
  history' : nr.length≤4+6*NavigationTraversal.count sr.dir
  size : v.size+a.ordinary.length+a.history.length=u.size+5+ol.length+nl.length+or_.length+nr.length
  higher_ : higher v.heap p=higher u.heap p
  mark : marker v.heap a.descriptor=marker u.heap a.descriptor

theorem divide_runs
    (ok : Prepared c fb u p a slot A marker_ st site_ low high d de ls cell rs)
    (live : A⊆u.heap.keys) (positive : 0<degree c.exponent) (full : 2*degree c.exponent≤st.arity) :
    ∃v sl sr j q e hdr ol nl or_ nr,Rise.divide.Runs u v (Carry.work st.arity)
        (u.size+Carry.space st.arity) ∧
      DividedParent c fb u v p a slot A st site_ low high d de ls cell rs sl sr j q e hdr ol nl or_ nr := by
  let s := u.base (R:=49) (K:=14)
  have safe := live_mask ok.free live
  have spine := ok.physical.spine
  have head := ok.physical.head
  have contents := ok.physical.contents
  have where_ := ok.cursor.cursor
  rw [ok.first_] at where_
  obtain ⟨refs,bounds⟩ := wire_parts ok.supplied
  have low_ : low∈sequence site_ low high := List.mem_append_right _ List.mem_cons_self
  have high_ : high∈sequence site_ low high :=
    List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨_,_,_,_,lo⟩ := (bounds _ low_).indexed _ List.mem_cons_self
  obtain ⟨_,_,_,_,hi⟩ := (bounds _ high_).indexed _ List.mem_cons_self
  unfold Contains at contents
  unfold Layout.kept at safe
  rw [ok.children] at contents refs bounds spine head safe lo hi
  obtain ⟨t,j,q,e,hdr,ol,nl,or_,nr,sl,sr,out,run,one_,two_,fst,snd,fresh,split_,twins,exterior,
      len,len',lim,lim',size,high_,term⟩ :=
    Rise.overflow_runs id (tokens a p u.heap A) s p a.descriptor a.header st site_ (degree c.exponent)
      low high d de ls cell rs a.ordinary a.history contents spine ok.prior head ok.cursor.page where_
      ok.cursor.left ok.cursor.right ok.cursor.degree (ok.cursor.count full) positive full ok.measure.1
      lo hi refs (by
        unfold tokens
        rw [projected_mask,ok.children]
        exact bounds) safe
  have call := NavigationOverflow.program.bank_runs (u.extra (R:=49) (K:=14)) run
  unfold s at call;rw [Store.extend_base] at call
  let v := t.extend (u.extra (R:=49) (K:=14))
  have bank (i : Fin 49) : v.reg (Fin.castAdd 14 i)=t.reg i := by
    simp only [v,Store.extend,Fin.addCases_left]
  have parts := Carry.parts (c:=c) full out
  have sum := congrArg List.length (List.take_append_drop (degree c.exponent) (sequence site_ low high))
  rw [List.length_append] at sum
  obtain ⟨length,pre⟩ := ok.measure
  have ordinary := ok.ordinary
  have history := ok.history
  refine ⟨v,sl,sr,j,q,e,hdr,ol,nl,or_,nr,call.mono ?_ ?_,out,(bank 1).trans one_,(bank 2).trans two_,
    (bank 47).trans fst,(bank 45).trans snd,fresh,split_,?_,exterior,len,len',lim,lim',size,high_,term⟩
  · unfold Carry.work NavigationPublishSplit.work;omega
  · unfold Carry.space NavigationPublishSplit.footprint
    rw [show (u.base (R:=49) (K:=14)).size=u.size from rfl]
    omega
  · unfold Layout.kept;rw [ok.children];exact twins

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
