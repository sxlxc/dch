module

public import DCH.Hull.ChartBucketRisePatchCascadeDivide
import Mathlib.Tactic

/-! A parent with room splices the sibling and publishes a new resident image at the same page address. -/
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

def layoutAfter (a : Layout) (ls : List Cell) (cell : Cell) (rs : List Cell)
    (d de j : ℕ) (ord nav : List ℕ) : Layout :=
  ⟨a.descriptor,a.header,ord,nav,newCells ls cell rs d de j,a.slot⟩

def packed (st : Entries) (site_ : Carry.Focus) (low high : Element) : Entries :=
  (Sentinels.Symbolic.RecordKeys.Store.pack low (sequence site_ low high) (st.arity+1)).ret

structure PackedParent (c : Config) (fb : Row) (u v : Split.Log.Mem) (p : ℕ)
    (a : Layout) (slot_ : ResidentFleet.Slot) (A : Finset ℕ)
    (st : Entries) (site_ : Carry.Focus) (low high : Element) (d de : ℕ)
    (ls : List Cell) (cell : Cell) (rs : List Cell)
    (j : ℕ) (ord nav : List ℕ) (side lo hi root : ℕ) : Prop where
  outcome : (st.repair (degree c.exponent) site_ (.two low high)).ret=.one (packed st site_ low high)
  addr : v.reg 45=.ptr p
  fresh : j∉u.heap.keys
  physical : Storage v.heap p slot_ (layoutAfter a ls cell rs d de j ord nav)
  source : NavigationRenewal.Source id (tokens a p u.heap A) id fb c.tag v.heap p
      (packed st site_ low high) a.header root nav
  sidecar : NavigationSidecar.At id (tokens a p u.heap A) fb c.tag (Arena.project v.heap)
      (packed st site_ low high) side lo hi
  bound : Bounds id (fun _ => lo) fb c.tag (Arena.project v.heap)
    (PageResidentMachine.item p (packed st site_ low high).dir)
  link : Held (Arena.project v.heap) a.header 3 (.ptr side)
  ordinary : ord.length≤1+12*(st.arity+1)
  history : nav.length≤4+6*NavigationTraversal.count (packed st site_ low high).dir
  size : v.size+a.ordinary.length+a.history.length=u.size+1+ord.length+nav.length
  higher_ : higher v.heap p=higher u.heap p
  keep : Preserves (a.kept p u.heap) ((layoutAfter a ls cell rs d de j ord nav).kept p v.heap)

theorem pack_runs
    (ok : Prepared c fb u p a slot A marker_ st site_ low high d de ls cell rs)
    (room : st.arity<2*degree c.exponent) :
    ∃v j ord nav side lo hi root,Up.fit.Runs u v (Carry.work st.arity) (u.size+Carry.space st.arity) ∧
      PackedParent c fb u v p a slot A st site_ low high d de ls cell rs j ord nav side lo hi root := by
  let s := u.base (R:=47) (K:=16)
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
  have refs := List.Forall₂.imp (fun _ _ t => t.1.mono keep) ok.supplied
  unfold Contains at resident
  unfold Carry.held at bounds refs lo
  rw [ok.children] at resident chain head bounds refs lo
  obtain ⟨v,j,ord,nav,side,b,e,root,run,page_,absent,spine,first,res,source_,at_,bound,
    link,small_,short,size,_,higher_,saved⟩ :=
    NavigationSpliceRepack.splice_preserving_runs id token id (fun _ : ℕ => 0) s p low es (st.arity+1)
      ls cell rs d de a.ordinary a.history resident chain ok.prior head ok.cursor.page ptr
      ok.cursor.left ok.cursor.right ok.cursor.arity pos lo refs bounds
  have call := NavigationSpliceRepack.program.bank_runs (u.extra (R:=47) (K:=16)) run
  unfold s at call;rw [Store.extend_base] at call
  have ordinary := ok.ordinary
  have history := ok.history
  have pre := ok.measure.2
  have count := Carry.pack_size low es (st.arity+1)
  refine ⟨_,j,ord,nav,side,b,e,root,call.mono ?_ ?_,NavigationRepairFocus.fits _ _ _ _ _ room,
    ?_,absent,⟨res,spine,first,ok.physical.header⟩,source_,at_,?_,link,?_,short,size,higher_,?_⟩
  · unfold Carry.work;omega
  · unfold Carry.space
    rw [show (u.base (R:=47) (K:=16)).size=u.size from rfl]
    omega
  · change (v.extend (u.extra (R:=47) (K:=16))).reg (Fin.castAdd 16 45)=_
    simp only [Store.extend,Fin.addCases_left];exact page_
  · exact bound.changeSlot (by simp [PageResidentMachine.item])
  · rw [←len];exact small_
  · unfold Layout.kept
    rw [ok.children]
    exact saved

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
