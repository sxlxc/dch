module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Publication
import Mathlib.Tactic

/-! Publication reads only the lane locator rows and their caches. A previous pass can clear retired shortcut and guard information elsewhere. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Reverse (Entry Sheet Links Fits EventAt)
open Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g g' : Heap} {east : Bool} {s t v : State}
  {es ys : List Entry} {en : Entry} {events old news : List Event} {item : Event}
  {q : Exact.Query} {j : BandJob} {z : BoundRec}
  {bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {e : EventAt w τ}
variable {marks rest : List (Bool × EventAt w τ)} {change : Bool → Update.Query}
  {r : TieBookWrapper.Row} {i : ℕ}

open DCH.Unified.Merger.PhysMergerFinal.CrossingWire (Edges)
variable {div : Heap} {wire : Edges} {mark : Bool × EventAt w τ}

theorem Published.lanes (a : Published w div item wire) :
    wire.a ∈ w.data.lane (!b) ∧ wire.b ∈ w.data.lane (!b) ∧
    wire.c ∈ w.data.lane b ∧ wire.d ∈ w.data.lane b := by
  obtain ⟨_,_,_,_,ok,rfl,_⟩ := a
  exact ⟨ok.first.1,ok.first.2,ok.second⟩

theorem Published.move (a : Published w div item wire)
    (ok : wire.Ready w.ext item)
    (same : ∀ d, ∀ v ∈ w.data.lane d,
      g.lookup v.addr = w.ext.lookup v.addr ∧ g.lookup v.cache = w.ext.lookup v.cache) :
    wire.Ready g item := by
  obtain ⟨ma,mb,mc,md⟩ := a.lanes
  have cache {d : Bool} {v : Loc} (m : v ∈ w.data.lane d) (rd : CrossingWire.Cached w.ext v) :
      CrossingWire.Cached g v := by
    obtain ⟨r,lk,ptr⟩ := rd
    exact ⟨r,(same _ _ m).2.trans lk,ptr⟩
  have src : ∃ d, wire.source ∈ w.data.lane d := locate a.ends.1
  obtain ⟨d,m⟩ := src
  obtain ⟨r,lk,nd⟩ := ok.node
  obtain ⟨u,rd,side⟩ := ok.side
  exact ⟨cache ma ok.ca,cache mb ok.cb,cache mc ok.cc,cache md ok.cd,
    ⟨r,(same _ _ ma).1.trans lk,nd⟩,⟨u,(same d _ m).1.trans rd,side⟩,
    ok.src,ok.dst,ok.distinct⟩

theorem wire_runs_of_lane (a : Output w τ s v es bands events div)
    (off : (CrossingWire.eventHeap (Emit.collect events [])).Disjoint g)
    (dis : div.Disjoint g)
    (same : ∀ d, ∀ v ∈ w.data.lane d,
      g.lookup v.addr = w.ext.lookup v.addr ∧ g.lookup v.cache = w.ext.lookup v.cache) :
    let qs := Emit.collect events []
    let start := CrossingWire.wireArgs (headE qs) (div ∪ (CrossingWire.eventHeap qs ∪ g))
    ∃ t d' c ps, CrossingWire.wireCrossingsRoutine.Runs start t (88*qs.length+1)
      (start.size+5*qs.length) ∧ CrossingWire.Output t qs div g d' c ps ∧
        ∀ p ∈ ps, Published w div p.event p.edges := by
  have inc : Contains w.ext w.ext := fun _ _ rd => rd
  have src := a.wire_input (g:=w.ext) (by
    intro i m n
    have old : i ∈ Emit.eventHeap (Emit.collect events []) := by
      rwa [←Finmap.mem_keys,Emit.event_keys,←CrossingWire.eventHeap_keys,Finmap.mem_keys]
    exact a.storage.sep i (Emit.collect_subset events i old)
      (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl n)))))
    (fun i m n => a.split.sep i m (Finmap.mem_union.mpr (.inl n))) inc
  have supply : Supply (Published w div) div g (Emit.collect events []) := by
    intro e m
    obtain ⟨q,good,rd,known⟩ := a.supply inc e m
    exact ⟨q,known.move good same,rd,known⟩
  apply wire_claims _ supply
  refine ⟨off,?_,src.keys,src.unique,src.queue,?_⟩
  · intro i m n
    rcases Finmap.mem_union.mp n with n|n
    · exact src.dividersSeparate _ m (Finmap.mem_union.mpr (.inl n))
    exact dis _ m n
  intro e m
  obtain ⟨q,ok,rd,_⟩ := supply _ m
  exact ⟨q,ok,rd⟩


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
