module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Uniform
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Wire
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Collected
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Specs
import Mathlib.Tactic

/-! Maintain the actual lane locators of each wire, and recover them for every interpretation of a collected event. -/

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

def Published (w : Work root I J K G u b flip p xs h f src out) (div : Heap)
    (item : Event) (wire : Edges) :=
  ∃ τ, ∃ e : EventAt w τ, ∃ east q, Found w τ east e q ∧ wire = edges east q ∧
    item.row = fields east q item.query.sep (item.row 3) ∧
    item.query.z = separator q ∧ div.lookup item.query.sep = some (divider q)

theorem first_mem (ok : Found w τ east e q) :
    firstNode east q ∈ w.data.lane (if east then b else !b) := by
  cases east
  · exact ok.first.1
  exact ok.second.1

theorem ready (ok : Found w τ east e q) (row : item.row = fields east q item.query.sep (item.row 3)) :
    (edges east q).Ready w.ext item := by
  have a := Contact.nodes (w.post.lanes _) ok.first.1
  have c := Contact.nodes (w.post.lanes _) ok.first.2
  have d := Contact.nodes (w.post.lanes _) ok.second.1
  have j := Contact.nodes (w.post.lanes _) ok.second.2
  obtain ⟨side,_,lk,tag⟩ := lane_side (w.post.lanes _) (first_mem ok)
  refine ⟨a.1,c.1,d.1,j.1,a.2,⟨_,lk,?_⟩,?_,?_,fun _ =>
    different w.post.lanes w.post.tagged ok.first.1 ok.second.1⟩
  · exact tag.trans (congrArg TieBookWrapper.bit side.symm)
  · rw [row];rfl
  rw [row];rfl

theorem Output.collected_at (a : Output w τ s v es bands events div)
    (m : item ∈ Emit.collect events []) :
    ∃ mark : Mark w τ, (mark ∈ bands.reverse.flatMap ends ∨ Outer w τ mark.1 mark.2) ∧ Stamped w τ div mark item := by
  obtain ⟨e,me,ys,rfl⟩ := from_collect m
  obtain ⟨pt,mem,ok⟩ := a.stamp me
  exact ⟨pt,mem,retie ok rfl⟩

theorem Published.ends (a : Published w div item wire) :
    wire.source ∈ w.data.all ∧ wire.target ∈ w.data.all ∧
    item.row 0 = .ptr wire.source.node ∧ item.row 1 = .ptr wire.target.node := by
  obtain ⟨_,_,east,q,ok,rfl,row,_⟩ := a
  rw [row]
  exact ⟨inAll (first_mem ok),by cases east;exact inAll ok.second.2;exact inAll ok.first.2,rfl,rfl⟩

theorem Published.identify (a : Published w div item wire) (other : Stamped w τ div mark item) :
    ∃ q, Found w τ mark.1 mark.2 q ∧ wire = edges mark.1 q ∧
      item.query.z = separator q := by
  obtain ⟨_,_,dir,r,first,rfl,old,_,read⟩ := a
  obtain ⟨q,second,row,key,lk⟩ := other
  have qr := same_query first second (Option.some.inj (read.symm.trans lk))
  subst r
  have ne := different w.post.lanes w.post.tagged second.first.1 second.second.1
  have src : (firstNode dir q).node = (firstNode mark.1 q).node :=
    Word.ptr.inj (congrFun (old.symm.trans row) 0)
  have same : dir = mark.1 := by
    cases eq : mark.1 <;> rw [eq] at src <;> cases dir
    · rfl
    · exact (ne src.symm).elim
    · exact (ne src).elim
    rfl
  rw [same]
  exact ⟨_,second,rfl,key⟩

theorem Output.supply (a : Output w τ s v es bands events div)
    (inc : Contains w.ext g) : Supply (Published w div) div g (Emit.collect events []) := by
  intro item m
  obtain ⟨⟨east,e⟩,_,q,found,row,key,rd⟩ := a.collected_at m
  exact ⟨_,(ready found row).move inc,rd,τ,e,east,q,found,rfl,row,key,rd⟩

theorem Output.wire_input (a : Output w τ s v es bands events div)
    (off : (CrossingWire.eventHeap (Emit.collect events [])).Disjoint g)
    (dis : div.Disjoint g) (inc : Contains w.ext g) :
    CrossingWire.Input (Emit.collect events []) div g := by
  have sep (i) (m : i ∈ events) : i.row 2 = .ptr i.query.sep := by
    obtain ⟨_,_,_,_,row,_⟩ := a.stamp m
    rw [row];rfl
  obtain ⟨keys,queue⟩ := collected_queue a.log.unique a.separate sep
  refine ⟨off,?_,by rw [keys,List.toFinset_reverse,a.keys],by rw [keys,List.nodup_reverse];exact a.separate,
    queue,?_⟩
  · intro i m n
    rcases Finmap.mem_union.mp n with event|mem
    · have live : i ∈ Emit.eventHeap (Emit.collect events []) := by
        rwa [←Finmap.mem_keys,Emit.event_keys,←CrossingWire.eventHeap_keys,Finmap.mem_keys]
      exact a.storage.sep _ (Emit.collect_subset events i live) (Finmap.mem_union.mpr (.inl m))
    exact dis i m mem
  intro item m
  obtain ⟨q,r,l,_⟩ := a.supply inc item m
  exact ⟨q,r,l⟩

theorem wire_runs (a : Output w τ s v es bands events div)
    (off : (CrossingWire.eventHeap (Emit.collect events [])).Disjoint g)
    (dis : div.Disjoint g) (inc : Contains w.ext g) :
    let qs := Emit.collect events []
    let start := CrossingWire.wireArgs (headE qs) (div ∪ (CrossingWire.eventHeap qs ∪ g))
    ∃ t d' c ps, CrossingWire.wireCrossingsRoutine.Runs start t (88*qs.length+1)
      (start.size+5*qs.length) ∧ CrossingWire.Output t qs div g d' c ps ∧
        ∀ p ∈ ps, Published w div p.event p.edges :=
  wire_claims (a.wire_input off dis inc) (a.supply inc)


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
