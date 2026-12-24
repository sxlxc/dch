module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Output
import Mathlib.Tactic

/-! The search directory can be chosen after emission without changing any physical data. -/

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

variable {div : Heap}

def retarget (change : Event → Update.Query) (item : Event) : Event :=
  { item with query := {change item with z := item.query.z, sep := item.query.sep} }

variable (change : Event → Update.Query)
theorem slots (events : List Event) : (events.map (retarget change)).map Event.slot =
    events.map Event.slot := by rw [List.map_map];rfl
theorem keys (events : List Event) :
    dividers (events.map (retarget change)) = dividers events := by
  unfold dividers
  rw [List.map_map];rfl

theorem heap (events : List Event) :
    Emit.eventHeap (events.map (retarget change)) = Emit.eventHeap events := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,Emit.eventHeap,Emit.eventHeap,ih];rfl

theorem head (events : List Event) :
    headE (events.map (retarget change)) = headE events := by rw [headE,slots];rfl

theorem retarget_links (a : Contact.Log g events) :
    Contact.Log g (events.map (retarget change)) := by
  refine ⟨by rw [slots];exact a.unique,?_,?_,?_⟩
  · intro e m
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp m
    exact a.live v mem
  · intro e m
    obtain ⟨v,mem,rfl⟩ := List.mem_map.mp m
    exact a.dividers v mem
  intro pre e rest eq
  obtain ⟨l,r,vs,rfl,cons⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨v,vs',rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp cons
  rw [head]
  exact a.links l v _ vs

theorem Output.retarget (a : Output w τ s v es bands events div)
    (change : Event → Update.Query) :
    Output w τ s v es bands (events.map (Ticket.retarget change)) div := by
  have rack : Refinement.rack w (events.map (Ticket.retarget change)) div =
      Refinement.rack w events div := by rw [Refinement.rack,heap];rfl
  refine ⟨a.bank,retarget_links _ a.log,by rw [Ticket.head];exact a.head,a.split,
    by rw [Ticket.keys];exact a.keys,by rw [Ticket.keys];exact a.separate,
    by rw [rack,Ticket.heap];exact a.storage,by rw [rack];exact a.sheet,?_⟩
  obtain ⟨high,low,east,west,ok⟩ := a.ordered
  refine ⟨high,low,east,west,?_⟩
  generalize high ++ bands.reverse.flatMap ends ++ low = bs at *
  clear a rack
  induction ok with
  | nil => exact .nil
  | cons first _ ih => exact .cons first ih


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
