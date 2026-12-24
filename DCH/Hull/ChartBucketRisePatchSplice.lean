module

public import DCH.Hull.ChartBucketRisePatchFinish
import Mathlib.Tactic

/-! A non-overflowing splice also produces a protected operand for its parent. Re-use the same protected packer and descriptor proof as the two-page overflow. -/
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

structure Guard (c post : Config) (epoch : Epoch) (fb : Row) (x : Leaf) (z : Parent)
    (o : Ordering) (a : Layout) (r : Splice) (u : Split.Log.Mem) (A : Finset ℕ) : Prop where
  safe : A⊆(a.kept (c.page z.1) u.heap).keys
  wired : List.Forall₂ (Wire post (masked a (c.page z.1) u.heap A) fb (flags a r epoch))
    r.descriptors (entries c epoch x z o)
  tip : ∀i,marker u.heap a.descriptor=some (.ptr i) → i∉A

theorem splice_operand (p : Prepared c post epoch fb x z o a r u)
    (guard_ : Guard c post epoch fb x z o a r u A)
    (page : u.reg 45=.ptr (c.page z.1)) (arity_ : u.reg 40=.scalar ((z.2.arity+1:ℕ):ℝ))
    (shape : namedSide c l=(Sentinels.Symbolic.RecordKeys.Store.pack (lo c epoch x z o)
      (entries c epoch x z o) (z.2.arity+1)).ret)
    {time peak} (run : fit.Runs u v time peak) :
    Bounds id (Carry.slot (region v.heap A)) fb post.tag (region v.heap A) (key c c.page 1 (z.1,l)) := by
  let addr := c.page z.1
  let es := entries c epoch x z o
  let prev := r.pre++r.current::r.rest
  let s := u.base (R:=47) (K:=16)
  have len : es.length=z.2.arity+1 := p.length
  have pos : es≠[] := by intro nil;rw [nil,List.length_nil] at len;omega
  have low : lo c epoch x z o∈es := List.mem_append_right _ List.mem_cons_self
  obtain ⟨image,n,resident⟩ := p.resident
  obtain ⟨refs,bounds⟩ := wire_parts guard_.wired
  have safe := guard_.safe
  have spine := p.spine
  have held := p.head
  simp only [masked,Layout.kept,p.children] at resident refs bounds safe spine held
  obtain ⟨pt,pr,edge⟩ := resident.tip.field
  have actual : s.heap.lookup addr=some pt := localKept _ (cells prev) _ _ (localKept _ a.ordinary _ _ pr)
  obtain ⟨m,g,edit,_,fresh_,chain,streamHead,extra,_,resPtr,_,frame_,coreEq⟩ :=
    NavigationChildren.splice_runs s r.pre r.current r.rest r.one r.two addr a.descriptor spine p.prior
      ⟨pt,actual,edge⟩ held page p.cursor p.first p.second
  let now := joined r g
  change externalHeap m.heap now=externalHeap s.heap prev at coreEq
  have state : NavigationRepack.Resident (externalHeap m.heap now) addr a.descriptor a.header image n
      a.ordinary a.history := coreEq ▸ resident
  have keep : Preserves (externalHeap s.heap prev) m.heap := coreEq ▸ localKept m.heap (cells now)
  have promote := use_spare (r:=addr) (d:=a.descriptor) (a:=a.header)
    (ord:=a.ordinary) (nav:=a.history) keep
  let avail := NavigationPublishSplit.available m.heap addr a.descriptor a.header a.ordinary (More A a.history)
  have saved_ : Kept (Arena.project (F:=4) (masked a addr s.heap A)) avail := by
    unfold avail;rw [←protected_project,masked,Layout.kept,p.children]
    exact NavigationSpliceRepack.projected (hide promote A.toList)
  have free (j) (mem : j∈cells now) :
      j∉addr::a.descriptor::a.header::More A a.history ∧ j∉a.ordinary := by
    have outside : j∉(addr::a.descriptor::a.header::a.ordinary)++a.history := fun hi => no_alias (Rise.live state j hi) mem
    have away : j∉A := by
      intro bad
      have seen := Payload.kept (spare_kept (externalHeap s.heap prev) addr a.descriptor a.header a.ordinary a.history) (safe bad)
      rw [←coreEq] at seen
      exact no_alias seen mem
    simp only [More,List.mem_cons,List.mem_append,not_or,Finset.mem_toList] at outside ⊢
    exact ⟨⟨outside.1.1,outside.1.2.1,outside.1.2.2.1,outside.2,away⟩,outside.1.2.2.2⟩

  have typed : List.Forall₂ (fun z e => Ref (Locate.addr post 0) avail (.tip e) z.descriptor) now es := by
    apply (List.forall₂_map_left_iff
      (R:=fun j e => Ref (Locate.addr post 0) avail (.tip e) j) (f:=Cell.descriptor)).mp
    simp only [addr,masked,Layout.kept,p.children] at saved_
    simpa [now,joined,NavigationOverflow.newCells,Splice.descriptors] using refs.imp (fun _ _ ref => ref.mono saved_)
  have stream : PagePackMachine.Forest (Locate.addr post 0) avail (NavigationChildren.start now) (es.map Page.tip) := by
    rw [show avail=Arena.project (F:=4) (Arena.clearedRows (Arena.clearedRows m.heap a.ordinary)
      (addr::a.descriptor::a.header::More A a.history)) from (projectedCore ..).symm] at typed ⊢
    exact NavigationChildren.forest _ now es
      (localized now addr a.descriptor a.header a.ordinary (More A a.history) chain.chain free) typed
  obtain ⟨row,read,hd⟩ := held
  have sep := NavigationPartition.separated resident r.current.address (List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self))
  have entry : m.heap.lookup a.descriptor=some row := (frame_ _ (fun eq => sep.1 (by simp [eq]))
    (fun eq => fresh_ (eq ▸ Finmap.mem_of_lookup_eq_some read))).trans read
  have same : NavigationChildren.start prev=NavigationChildren.start now := by cases eq : r.pre <;> simp [prev,now,joined,NavigationOverflow.newCells,eq,NavigationChildren.start]
  have liveA := safe.trans (Payload.kept promote)
  obtain ⟨_,_,_,_,saved⟩ := (bounds _ low).indexed _ List.mem_cons_self
  simp only [addr,masked,Layout.kept,p.children] at saved_
  obtain ⟨k,_,_,packed,_,pub,vis,_,_,_,_,_,mark,num⟩ := Rise.repack m (lo c epoch x z o) es
    (z.2.arity+1) (NavigationSpliceRepack.lift resident keep) ⟨row,entry,hd.trans same⟩ resPtr streamHead
    (extra.trans arity_) pos (saved.mono saved_) stream (fun e he => (bounds e he).mono saved_)
    (liveA.trans (Payload.kept (localKept _ _)))
  have whole := NavigationSpliceRepack.program.bank_runs (u.extra (R:=47) (K:=16))
    (Routine.seq_runs 0 edit packed)
  unfold s at whole;rw [Store.extend_base] at whole
  rw [PairPage.identical run whole]
  have clear : addr∉A ∧ a.descriptor∉A ∧ a.header∉A := by
    rw [spare_keys] at liveA
    have off {i} (hit : i∈A) := (Finset.mem_sdiff.mp (liveA hit)).2
    exact ⟨fun hit => off hit (by simp),fun hit => off hit (by simp),fun hit => off hit (by simp)⟩
  have free_ (i) (hit : marker k.heap a.descriptor=some (.ptr i)) : i∉A := by
    apply guard_.tip
    rw [mark,Shield.marker,entry] at hit
    rw [Shield.marker,read];exact hit
  obtain ⟨_,_,_,_,_,bound⟩ := Rise.operand pub vis num clear free_ id addr rfl
  rw [mask_project,←shape,namedSide,Carry.datum_eq] at bound
  exact Carry.to_slot bound

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
