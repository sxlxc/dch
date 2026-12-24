module

public import DCH.Hull.ChartBucketFitShieldPack
import Mathlib.Tactic

/-! Thread the additional exclusion through the real splice cursor,
child-list packing, numeric publication and navigation rebuild. The
ordinary costed run and this footprint proof have identical output. -/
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

open Shield (Visible More repack)
open NavigationChildren (cells)
open NavigationCommit (core)
open NavigationSpliceRepack (localized projectedCore hide no_alias)
open PairPage (mask)
open PageEditMachine (Ref)
variable {A : Finset ℕ}

def masked (a : Layout) (p : ℕ) (h : Rows 6) (A : Finset ℕ) :=
  mask (a.kept p h) A

theorem projected_mask (a : Layout) (p : ℕ) (h : Rows 6) (A : Finset ℕ) :
    Arena.project (F:=4) (masked a p h A)=
      core (Arena.clearedRows (externalHeap h a.children) a.ordinary) p a.descriptor a.header (More A a.history) := by
  rw [←projectedCore]
  apply Finmap.ext_lookup
  intro i
  simp only [masked,Layout.kept,mask,Arena.project_lookup,Arena.clearedRows_lookup,More,
    List.mem_cons,List.mem_append,Finset.mem_toList]
  split_ifs <;> first | rfl | simp_all

theorem shield_splice (p : Prepared c post epoch fb x z o a r u)
    (page : u.reg 45=.ptr (c.page z.1)) (arity_ : u.reg 40=.scalar ((z.2.arity+1:ℕ):ℝ))
    (shape : namedSide c l=(Sentinels.Symbolic.RecordKeys.Store.pack (lo c epoch x z o)
      (entries c epoch x z o) (z.2.arity+1)).ret)
    (wired : List.Forall₂ (Wire post (masked a (c.page z.1) u.heap A) fb (flags a r epoch))
      r.descriptors (entries c epoch x z o))
    (safe : A⊆(a.kept (c.page z.1) u.heap).keys)
    {time peak} (run : fit.Runs u v time peak) :
    Visible (Locate.addr post 0) (flags a r epoch) fb post.tag v.heap (c.page z.1) a.header (namedSide c l) A ∧
      Shield.marker v.heap a.descriptor=Shield.marker u.heap a.descriptor := by
  let addr := c.page z.1
  let es := entries c epoch x z o
  let prev := r.pre++r.current::r.rest
  let s := u.base (R:=47) (K:=16)
  have len : es.length=z.2.arity+1 := p.length
  have pos : es≠[] := by intro nil;rw [nil,List.length_nil] at len;omega
  have low : lo c epoch x z o∈es := List.mem_append_right _ List.mem_cons_self
  obtain ⟨image,n,resident⟩ := p.resident
  obtain ⟨refs,bounds⟩ := wire_parts wired
  rw [projected_mask] at refs bounds
  have spine := p.spine
  have held := p.head
  unfold Layout.kept at safe
  rw [p.children] at resident refs bounds spine held safe
  obtain ⟨ptr,pr,edge⟩ := resident.tip.field
  have source := localKept s.heap (cells prev)
  have live := localKept (externalHeap s.heap prev) a.ordinary
  have exposed : s.heap.lookup addr=some ptr := source _ _ (live _ _ pr)
  obtain ⟨m,g,edit,_,_,chain,streamHead,extra,_,resPtr,_,_,coreEq⟩ :=
    NavigationChildren.splice_runs s r.pre r.current r.rest r.one r.two addr a.descriptor spine p.prior
      ⟨ptr,exposed,edge⟩ held page p.cursor p.first p.second
  let now := joined r g
  change externalHeap m.heap now=externalHeap s.heap prev at coreEq
  let q := Arena.clearedRows m.heap a.ordinary
  let avoid := More A a.history
  let body := Arena.clearedRows (externalHeap m.heap now) a.ordinary
  have safe_ : A⊆(Arena.clearedRows body (addr::a.descriptor::a.header::a.history)).keys := by
    unfold body;rw [coreEq];exact safe
  have state : NavigationRepack.Resident (externalHeap m.heap now) addr a.descriptor a.header image n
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
  let child := Locate.addr post 0
  have ee := projectedCore q addr a.descriptor a.header avoid
  have typed : List.Forall₂ (fun z e => Ref child
      (Arena.project (Arena.clearedRows q (addr::a.descriptor::a.header::avoid))) (.tip e) z.descriptor) now es := by
    rw [ee]
    apply (List.forall₂_map_left_iff
      (R:=fun j e => Ref child (core q addr a.descriptor a.header avoid) (.tip e) j) (f:=Cell.descriptor)).mp
    simpa [now,joined,NavigationOverflow.newCells,Splice.descriptors] using refs.imp (fun _ _ ref => ref.mono saved_)
  have stream := NavigationChildren.forest child now es
    (localized now addr a.descriptor a.header a.ordinary avoid chain.chain free) typed
  rw [ee] at stream
  obtain ⟨_,_,_,_,saved⟩ := (bounds _ low).indexed _ List.mem_cons_self
  have liveA : A⊆q.keys := by
    intro i hi
    exact Payload.kept (hide (localKept _ _) a.ordinary) (imageRows hi)
  obtain ⟨k,_,_,packed,visible,ptr'⟩ := repack child (flags a r epoch) m (lo c epoch x z o) es
    (z.2.arity+1) a.ordinary a.history (NavigationSpliceRepack.lift resident keep) streamHead
    (fun bad => (pos bad).elim) resPtr (extra.trans arity_) (saved.mono saved_) stream
    (fun e he => (bounds e (by simpa [pos] using he)).mono saved_) liveA
  have whole := NavigationSpliceRepack.program.bank_runs (u.extra (R:=47) (K:=16))
    (Routine.seq_runs 0 edit packed)
  unfold s at whole;rw [Store.extend_base] at whole
  rw [PairPage.identical run whole,shape]
  obtain ⟨_,_,desc,_⟩ := resident.tip.descriptor
  have first := source _ _ (live _ _ desc)
  have second := keep _ _ (live _ _ desc)
  refine ⟨visible,ptr'.trans ?_⟩
  change Shield.marker m.heap a.descriptor=Shield.marker s.heap a.descriptor
  rw [Shield.marker,Shield.marker,first,second]

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
