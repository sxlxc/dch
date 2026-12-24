module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericOverflow
public import DCH.Hull.ChartBucketRisePatchCascadeDivide
import Mathlib.Tactic

/-! Recover the two reusable page layouts returned by the overflowing arm of the actual register-bank program. -/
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
  {cell : Cell} {depth : ℕ} {sl sr : Entries} {other_ desc hdr : ℕ} {ol nl or_ nr : List ℕ}
open Numeric (Duplex)

def rebuilt (a : Layout) (d hd : ℕ) (ord nav : List ℕ) (cs : List Cell) : Layout :=
  ⟨d,hd,ord,nav,cs,a.slot⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem DividedParent.duplex {time peak}
    (ok : Prepared c fb u p a slot A marker_ st site_ low high d de ls cell rs)
    (live : A⊆u.heap.keys)
    (positive : 0<degree c.exponent) (full : 2*degree c.exponent≤st.arity)
    (execution : Rise.divide.Runs u v time peak)
    (done : DividedParent c fb u v p a slot A st site_ low high d de ls cell rs sl sr j other_ desc hdr ol nl or_ nr)
    (pins : Numeric.Pointers (Arena.project v.heap) (newCells ls cell rs d de j) (sequence site_ low high)) :
    let cs := newCells ls cell rs d de j
    Duplex v.heap fb c.tag p (rebuilt a a.descriptor a.header ol nl (cs.take (degree c.exponent))) sl ∧
      Duplex v.heap fb c.tag other_ (rebuilt a desc hdr or_ nr (cs.drop (degree c.exponent))) sr := by
  let s := u.base (R:=49) (K:=14)
  let es := sequence site_ low high
  have len : es.length=st.arity+1 := ok.measure.1
  have pos : es≠[] := by intro nil;rw [nil,List.length_nil] at len;omega
  have resident := ok.physical.contents
  have chain := ok.physical.spine
  have head := ok.physical.head
  have ptr := ok.cursor.cursor
  rw [ok.first_] at ptr
  have keep : Kept (Arena.project (masked a p u.heap A)) (Carry.held a p u.heap) := by
    rw [←Carry.held_eq];exact NavigationSpliceRepack.projected (mask_keep _ _)
  let token := tokens a p u.heap A
  have bounds : ∀z∈es,Bounds id token fb c.tag (Carry.held a p u.heap) z := by
    intro z hz
    obtain ⟨_,tip⟩ := Carry.tip_mem ok.supplied hz
    exact tip.2.mono keep
  have low_ : low∈es := List.mem_append_right _ List.mem_cons_self
  obtain ⟨_,_,_,_,lo⟩ := (bounds _ low_).indexed _ List.mem_cons_self
  have high_ : high∈es := List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨_,_,_,_,hi⟩ := (bounds _ high_).indexed _ List.mem_cons_self
  have refs := List.Forall₂.imp (fun _ _ t => t.1.mono keep) ok.supplied
  unfold Contains at resident
  unfold Carry.held at bounds refs lo hi
  rw [ok.children] at resident chain head bounds refs lo hi
  have safe := live_mask ok.free live
  have spine_ := ok.physical.spine
  have head_ := ok.physical.head
  have contents := ok.physical.contents
  have where_ := ok.cursor.cursor
  rw [ok.first_] at where_
  obtain ⟨raw_,bounds_⟩ := wire_parts ok.supplied
  have low_ : low∈sequence site_ low high := List.mem_append_right _ List.mem_cons_self
  have high_ : high∈sequence site_ low high :=
    List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨_,_,_,_,lo_⟩ := (bounds_ _ low_).indexed _ List.mem_cons_self
  obtain ⟨_,_,_,_,hi_⟩ := (bounds_ _ high_).indexed _ List.mem_cons_self
  unfold Contains at contents
  unfold Layout.kept at safe
  rw [ok.children] at contents raw_ bounds_ spine_ head_ safe lo_ hi_
  obtain ⟨t,_,_,_,_,_,_,_,_,_,_,_,run,_⟩ :=
    Rise.overflow_runs id (tokens a p u.heap A) s p a.descriptor a.header st site_ (degree c.exponent)
      low high d de ls cell rs a.ordinary a.history contents spine_ ok.prior head_ ok.cursor.page where_
      ok.cursor.left ok.cursor.right ok.cursor.degree (ok.cursor.count full) positive full ok.measure.1
      lo_ hi_ raw_ (by
        unfold tokens
        rw [projected_mask,ok.children]
        exact bounds_) safe
  have call := NavigationOverflow.program.bank_runs (u.extra (R:=49) (K:=14)) run
  unfold s at call;rw [Store.extend_base] at call
  have eq := PairPage.identical execution call
  subst v
  have bank (i : Fin 49) :
      (t.extend (u.extra (R:=49) (K:=14))).reg (Fin.castAdd 14 i)=t.reg i := by
    simp only [Store.extend,Fin.addCases_left]
  have symbolic := done.outcome
  rw [NavigationRepairFocus.overflow _ _ _ _ _ full] at symbolic
  obtain ⟨rfl,rfl⟩ := BTree.Growth.two.inj symbolic
  let cs := newCells ls cell rs d de j
  let left := rebuilt a a.descriptor a.header ol nl (cs.take (degree c.exponent))
  let right := rebuilt a desc hdr or_ nr (cs.drop (degree c.exponent))
  exact Numeric.overflow (s:=s) (t:=t) (st:=st) (f:=site_) (degree:=degree c.exponent)
    (L:=left) (R:=right) (slots:=token) resident chain ok.prior head ok.cursor.page ptr
    ok.cursor.left ok.cursor.right ok.cursor.degree (ok.cursor.count full) positive full len lo hi refs bounds
    run ((bank 45).symm.trans done.right_) ((bank 2).symm.trans done.second_)
    ⟨done.split_.left,Numeric.sequence_of_rows done.split_.leftChildren.chain,
      List.forall₂_take _ pins⟩
    ⟨done.split_.right,Numeric.sequence_of_rows done.split_.rightChildren.chain,
      List.forall₂_drop _ pins⟩

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
