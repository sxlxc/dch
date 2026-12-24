module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericDegree
import Mathlib.Tactic

/-! The physical splice and degree cut build two reusable pages on an overflowing parent. -/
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

variable {r' : Splice} {B : Finset ℕ}

open Sentinels.Symbolic (nodes powers)
open SymbolicPath (Snapshot)
variable {tX : Tier n} {yT : Tier (height+1)}

variable {marks : ℕ→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store ℕ} {tag : Point→ℕ}
open NavigationSpliceRepack (hide)
open PageResidentMachine (item)
open PageEditMachine (keyRow descRow)
open QueryPageMachine (endpoint)
open BTree.Addressed.DirectoryMachine (Stored)
variable {h₀ h₁ h₂ : Rows 4} {lo hi root_ : ℕ}

namespace Numeric
open NavigationCommit (core ParentTip)
open NavigationRetirement (Owned)
open PagePackMachine (Forest)
open Arena (clearedRows)
open NavigationSpliceRepack (projected)
variable {α : Type} {addr flag : α→ℕ}
  {s₀ s₁ s₂ : NavigationPageArena.Mem}
  {fallback : Item α} {xs : List (Item α)} {arity : ℕ}
  {prev old : List ℕ} {cell hd_ : ℕ} {head : Word}
  {image : Incremental.ResidentBase.Image}

open NavigationRepack (Resident)
open Patch (Encased)
open NavigationPublishSplit (available_kept)
local notation "Packed" => Sentinels.Symbolic.RecordKeys.Store.pack
variable {ys : List (Item ℕ)} {firstKey : Item ℕ}
local notation "beforeCore" => NavigationPublishSplit.available
variable {sL sR : NavigationPublishSplit.Mem} {fallbackL fallbackR : Item ℕ}
    {left right : List (Item ℕ)} {arityR reg' : ℕ}
    {pre tail_ : List Cell} {old_ : List ℕ} {c₀ : Cell}
open NavigationOverflow (sequence newCells)

set_option maxRecDepth 4096 in
theorem overflow {time peak} {s t : NavigationPublishSplit.Mem} {r dLo dHi degree : ℕ}
    {evict : List ℕ} {pre post : List Cell} {c : Cell}
    {f : Page.Focus ℕ} {left right : Item ℕ}
    (resident : NavigationRepack.Resident (externalHeap s.heap (pre++c::post)) r L.descriptor L.header image n evict old_)
    (spine : Spine s.heap (pre++c::post)) (before : ∀j∈pre,j.descriptor≠c.descriptor)
    (head : ∃ row,s.heap.lookup L.descriptor=some row ∧ row 4=NavigationChildren.start (pre++c::post))
    (dest : s.reg 45=.ptr r) (target : s.reg 0=.ptr c.descriptor) (one : s.reg 1=.ptr dLo) (two : s.reg 2=.ptr dHi)
    (count : s.reg 26=.scalar (degree:ℝ)) (rightCount : s.reg 48=.scalar ((st.arity+1-degree:ℕ):ℝ))
    (positive : 0<degree) (full : 2*degree≤st.arity) (measured : (sequence f left right).length=st.arity+1)
    (ltip : Ref id (beforeCore (externalHeap s.heap (pre++c::post)) r L.descriptor L.header evict old_) (.tip left) i)
    (rtip : Ref id (beforeCore (externalHeap s.heap (pre++c::post)) r L.descriptor L.header evict old_) (.tip right) j)
    (refs : List.Forall₂ (fun z e => Ref id (beforeCore (externalHeap s.heap (pre++c::post)) r L.descriptor L.header evict old_) (.tip e) z)
      (pre.map Cell.descriptor++dLo::dHi::post.map Cell.descriptor) (sequence f left right))
    (bounds : ∀e∈sequence f left right,NavigationBuildMachine.Bounds id slots fb tag (beforeCore (externalHeap s.heap (pre++c::post)) r L.descriptor L.header evict old_) e)
    (execution : NavigationOverflow.program.Runs s t time peak)
    (other : t.reg 45=.ptr reg') (second_ : t.reg 2=.ptr R.descriptor)
    (l_ : Output t.heap fb tag slots r L image n left ((sequence f left right).take degree) degree)
    (r_ : Output t.heap fb tag slots reg' R emptyImage 0 right ((sequence f left right).drop degree) (st.arity+1-degree)) :
    Duplex t.heap fb tag r L (Packed left ((sequence f left right).take degree) degree).ret ∧
    Duplex t.heap fb tag reg' R (Packed right ((sequence f left right).drop degree) (st.arity+1-degree)).ret := by
  let inp := s.base (R:=47) (K:=2)
  let before_ := pre++c::post
  let es := sequence f left right
  obtain ⟨p,pr,port⟩ := resident.tip.field
  have actual : s.heap.lookup r=some p := localKept _ (cells before_) _ _ (localKept _ evict _ _ pr)
  obtain ⟨m,g,edit,_,fresh,chain,_,_,deg,res,_,frame,core⟩ :=
    NavigationChildren.splice_runs inp pre c post dLo dHi r L.descriptor spine before ⟨_,actual,port⟩ head dest target one two
  let x := m.extend (s.extra (R:=47) (K:=2))
  let now := newCells pre c post dLo dHi g
  have call := NavigationChildren.program.bank_runs (s.extra (R:=47) (K:=2)) edit
  rw [Store.extend_base] at call
  change externalHeap x.heap now=externalHeap s.heap before_ at core
  have src : NavigationRepack.Resident (externalHeap x.heap now) r L.descriptor L.header image n evict old_ := core ▸ resident
  obtain ⟨row,read,hd⟩ := head
  have sep := NavigationPartition.separated resident c.address (List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self))
  have entry : x.heap.lookup L.descriptor=some row := (frame L.descriptor (fun eq => sep.1 (by simp [eq])) (fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some read))).trans read
  have same : NavigationChildren.start before_=NavigationChildren.start now := by cases pre <;> rfl
  have typed : List.Forall₂ (fun z e => Ref id (beforeCore (externalHeap x.heap now) r L.descriptor L.header evict old_) (.tip e) z.descriptor) now es := by
    rw [core];apply (List.forall₂_map_left_iff (R:=fun j e => Ref id (beforeCore (externalHeap s.heap before_) r L.descriptor L.header evict old_) (.tip e) j)
      (f:=Cell.descriptor)).mp
    simpa [now,newCells] using refs
  obtain ⟨t',_,_,_,_,_,_,_,part,_⟩ :=
    NavigationPartition.at_degree_runs id slots x r L.descriptor L.header now es left right degree (st.arity+1-degree) evict old_ src chain
      ⟨_,entry,hd.trans same⟩ res (deg.trans count) rightCount positive (by change degree<(sequence f left right).length;omega)
      (core ▸ ltip) (core ▸ rtip) typed (core ▸ bounds)
  have all_ := Routine.seq_runs 0 call part
  have eq := PairPage.identical execution all_
  subst t'
  exact at_degree (s:=x) (L:=L) (R:=R) (entries:=es) (left:=left) (right:=right) (slots:=slots)
    (g:=degree) (atRight:=st.arity+1-degree) (i:=i) (j:=j) src chain
    ⟨_,entry,hd.trans same⟩ res (deg.trans count) rightCount positive
    (by change degree<(sequence f left right).length;omega)
    (core ▸ ltip) (core ▸ rtip) typed (core ▸ bounds) part other second_ l_ r_

end Numeric

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
