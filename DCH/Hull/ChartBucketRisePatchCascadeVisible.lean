module

public import DCH.Hull.ChartBucketRisePatchCascadePack
import Mathlib.Tactic

/-! Re-run the deterministic parent splice proof with the excluded chart rows masked from every navigation source. -/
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

theorem pack_visible
    (ok : Prepared c fb u p a slot A marker_ st site_ low high d de ls cell rs)
    (live : A⊆u.heap.keys)
    {time peak} (run : Up.fit.Runs u v time peak) :
    Shield.Visible id (tokens a p u.heap A) fb c.tag v.heap p a.header (packed st site_ low high) A ∧
      Shield.Numeric v.heap a.descriptor A ∧ marker v.heap a.descriptor=marker u.heap a.descriptor := by
  let addr := p
  let es := sequence site_ low high
  let prev := ls++cell::rs
  let s := u.base (R:=47) (K:=16)
  let token := tokens a p u.heap A
  have len : es.length=st.arity+1 := ok.measure.1
  have pos : es≠[] := by intro nil;rw [nil,List.length_nil] at len;omega
  have small : low∈es := List.mem_append_right _ List.mem_cons_self
  have resident := ok.physical.contents
  have safe := live_mask ok.free live
  have spine := ok.physical.spine
  have held := ok.physical.head
  have dest := ok.cursor.cursor
  rw [ok.first_] at dest
  have refs := List.Forall₂.imp (fun _ _ t => t.1) ok.supplied
  have bounds : ∀z∈es,Bounds id token fb c.tag (Arena.project (masked a p u.heap A)) z := by
    intro z hz
    obtain ⟨_,tip⟩ := Carry.tip_mem ok.supplied hz
    exact tip.2
  rw [projected_mask] at refs bounds
  unfold Contains at resident
  unfold Layout.kept at safe
  rw [ok.children] at resident refs bounds spine held safe
  obtain ⟨ptr,pr,edge⟩ := resident.tip.field
  have source := localKept s.heap (cells prev)
  have live := localKept (externalHeap s.heap prev) a.ordinary
  have exposed : s.heap.lookup addr=some ptr := source _ _ (live _ _ pr)
  obtain ⟨m,g,edit,_,_,chain,streamHead,extra,_,resPtr,_,_,coreEq⟩ :=
    NavigationChildren.splice_runs s ls cell rs d de addr a.descriptor spine ok.prior
      ⟨ptr,exposed,edge⟩ held ok.cursor.page dest ok.cursor.left ok.cursor.right
  let now := newCells ls cell rs d de g
  change externalHeap m.heap now=externalHeap s.heap prev at coreEq
  let q := Arena.clearedRows m.heap a.ordinary
  let avoid := More A a.history
  let body := Arena.clearedRows (externalHeap m.heap now) a.ordinary
  have safe_ : A⊆(Arena.clearedRows body (addr::a.descriptor::a.header::a.history)).keys := by
    unfold body;rw [coreEq];exact safe
  have state : NavigationRepack.Resident (externalHeap m.heap now) addr a.descriptor a.header slot.image slot.history
      a.ordinary a.history := coreEq ▸ resident
  have keep : Preserves (externalHeap s.heap prev) m.heap := coreEq ▸ localKept m.heap (cells now)
  have saved_ := NavigationSpliceRepack.core_kept (hide keep a.ordinary) addr a.descriptor a.header avoid
  have clean := localKept (externalHeap m.heap now) a.ordinary
  obtain ⟨_,_,dp,_⟩ := state.tip.descriptor
  obtain ⟨_,pR,_⟩ := state.tip.field
  obtain ⟨_,hR,_⟩ := state.base.header
  have spill {i} (alive : i∈body.keys) : i∈(externalHeap m.heap now).keys :=
    Payload.kept clean alive
  have imageRows {i} (mem : i∈A) : i∈body.keys := Payload.kept (localKept _ _) (safe_ mem)
  have free (j) (mem : j∈cells now) : j∉addr::a.descriptor::a.header::avoid ∧ j∉a.ordinary := by
    have outside (i) (alive : i∈body.keys) : j≠i := fun eq => no_alias (spill alive) (eq ▸ mem)
    simp only [avoid,More,List.mem_cons,List.mem_append,not_or,Finset.mem_toList]
    exact ⟨⟨outside _ (Finmap.mem_of_lookup_eq_some pR),outside _ (Finmap.mem_of_lookup_eq_some dp),
      outside _ (Finmap.mem_of_lookup_eq_some hR),
      (fun has => no_alias (spill (state.nav.managed.live (List.mem_toFinset.mpr has))) mem),
      (fun has => no_alias (spill (imageRows has)) mem)⟩,
      fun has => no_alias (state.receipt.managed.live (List.mem_toFinset.mpr has)) mem⟩
  let child : ℕ→ℕ := id
  have ee := projectedCore q addr a.descriptor a.header avoid
  have typed : List.Forall₂ (fun z e => Ref child
      (Arena.project (Arena.clearedRows q (addr::a.descriptor::a.header::avoid))) (.tip e) z.descriptor) now es := by
    rw [ee]
    apply (List.forall₂_map_left_iff
      (R:=fun j e => Ref child (NavigationCommit.core q addr a.descriptor a.header avoid) (.tip e) j) (f:=Cell.descriptor)).mp
    simpa [now,NavigationOverflow.newCells,Carry.stream] using refs.imp (fun _ _ ref => ref.mono saved_)
  have stream := NavigationChildren.forest child now es
    (localized now addr a.descriptor a.header a.ordinary avoid chain.chain free) typed
  rw [ee] at stream
  obtain ⟨_,_,_,_,saved⟩ := (bounds _ small).indexed _ List.mem_cons_self
  have liveA : A⊆q.keys := by
    intro i hi
    exact Payload.kept (hide (localKept _ _) a.ordinary) (imageRows hi)
  obtain ⟨k,_,_,packed,visible,ptr'⟩ := Shield.repack child token m low es
    (st.arity+1) a.ordinary a.history (NavigationSpliceRepack.lift resident keep) streamHead
    (fun bad => (pos bad).elim) resPtr (extra.trans ok.cursor.arity) (saved.mono saved_) stream
    (fun e he => (bounds e (by simpa [pos] using he)).mono saved_) liveA
  obtain ⟨_,_,_,ident,numeric⟩ := Shield.numeric_repack child token m low es
    (st.arity+1) a.ordinary a.history (NavigationSpliceRepack.lift resident keep) streamHead
    (fun bad => (pos bad).elim) resPtr (extra.trans ok.cursor.arity) (saved.mono saved_) stream
    (fun e he => (bounds e (by simpa [pos] using he)).mono saved_) liveA
  rw [←PairPage.identical packed ident] at numeric
  have whole := NavigationSpliceRepack.program.bank_runs (u.extra (R:=47) (K:=16))
    (Routine.seq_runs 0 edit packed)
  unfold s at whole;rw [Store.extend_base] at whole
  rw [PairPage.identical run whole]
  obtain ⟨_,_,desc,_⟩ := resident.tip.descriptor
  have first := source _ _ (live _ _ desc)
  have second := keep _ _ (live _ _ desc)
  refine ⟨visible,numeric,ptr'.trans ?_⟩
  change Shield.marker m.heap a.descriptor=Shield.marker s.heap a.descriptor
  rw [Shield.marker,Shield.marker,first,second]


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
