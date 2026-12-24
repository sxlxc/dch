module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericDivide
public import DCH.Hull.ChartBucketRisePatchCascadeOutput
import Mathlib.Tactic

/-! A parent absorbing an additional child also receives a reusable pair of directories. -/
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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem PackedParent.duplex {time peak} {lo hi : ℕ}
    (ok : Prepared c fb u p a slot A marker_ st site_ low high d de ls cell rs)
    (execution : Up.fit.Runs u v time peak)
    (made : PackedParent c fb u v p a slot A st site_ low high d de ls cell rs j ord nav side lo hi root)
    (pins : Numeric.Pointers (Arena.project v.heap) (newCells ls cell rs d de j) (sequence site_ low high)) :
    Duplex v.heap fb c.tag p (layoutAfter a ls cell rs d de j ord nav) (packed st site_ low high) := by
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
  let prev := ls++cell::rs
  obtain ⟨r,pr,edge⟩ := resident.tip.field
  have exposed : s.heap.lookup p=some r := localKept _ (cells prev) _ _ (localKept _ a.ordinary _ _ pr)
  obtain ⟨m,g,edit,_,_,spine,streamHead,extra,_,resPtr,_,_,coreEq⟩ :=
    NavigationChildren.splice_runs s ls cell rs d de p a.descriptor chain ok.prior
      ⟨_,exposed,edge⟩ head ok.cursor.page ptr ok.cursor.left ok.cursor.right
  let now := newCells ls cell rs d de g
  change externalHeap m.heap now=externalHeap s.heap prev at coreEq
  have state : NavigationRepack.Resident (externalHeap m.heap now) p a.descriptor a.header
      slot.image slot.history a.ordinary a.history := coreEq ▸ resident
  have cover : Preserves (externalHeap s.heap prev) m.heap := coreEq ▸ localKept m.heap (cells now)
  have saved := NavigationSpliceRepack.core_kept (hide cover a.ordinary) p a.descriptor a.header a.history
  let local_ := NavigationPublishSplit.available m.heap p a.descriptor a.header a.ordinary a.history
  have typed : List.Forall₂ (fun z e => Ref id local_ (.tip e) z.descriptor) now es := by
    apply (List.forall₂_map_left_iff (R:=fun j e => Ref id local_ (.tip e) j) (f:=Cell.descriptor)).mp
    simpa [now,newCells,Carry.stream,local_,NavigationPublishSplit.available,es] using refs.imp (fun _ _ ref => ref.mono saved)
  have stream := NavigationPartition.packable id now p a.descriptor a.header a.ordinary a.history es
    spine.chain (NavigationPartition.separated state) typed
  have bound (e) (he : e∈es) := (bounds e he).mono saved
  have fresh := NavigationSpliceRepack.lift resident cover
  obtain ⟨t,_,_,_,_,_,_,pack,_⟩ := NavigationRepack.repack_runs id token id id m p low es (st.arity+1)
    a.ordinary a.history fresh streamHead (fun bad => (pos bad).elim) resPtr (extra.trans ok.cursor.arity)
    (lo.mono saved) stream (fun e he => bound e (by simpa [pos] using he))
  have call := NavigationSpliceRepack.program.bank_runs (u.extra (R:=47) (K:=16))
    (Routine.seq_runs 0 edit pack)
  unfold s at call;rw [Store.extend_base] at call
  have eq := PairPage.identical execution call
  subst v
  let T := layoutAfter a ls cell rs d de j ord nav
  have same : NavigationChildren.start now=NavigationChildren.start T.children := by cases ls <;> rfl
  rw [same] at stream
  exact Numeric.dual (s₀:=m) (s₁:=t) (a:=T) (slots:=token) (ys:=es) fresh (streamHead.trans same)
    pos resPtr (extra.trans ok.cursor.arity) (lo.mono saved) stream bound pack (fun _ _ rd => rd)
    made.published (Numeric.sequence_of_rows made.physical.spine.chain) pins

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
