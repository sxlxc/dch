module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Extra
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Reduced
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Grouped
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

open Launch (Report Board Snapshot StageWidth Register treeSlot helper Refreshed baseHeap)
open FrontWire (Source Load pair)
open Mixed.Sweep (Wide WideMem mid enter)
open GuardWindowBridge Schedule
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}
variable {y : SiteData} {n : ℕ} {v : State} {l : Line}

variable {r : Report} {regs : Register} {a : Enclosed w t} {prior rows : List SiteData}
  {g : Heap} {k limit : ℕ}

open Launch (seekOnly selectTime regAt tableMem argReg Width StoreAt table)
open Probe (Count pos)
variable {i : Fin 24} {y₀ : StoreAt}

open Launch (Charge Paid refreshRate workspace)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Launch (End oldInner oldOuter edited family firstX lastX Found Holds index)
open Refresh (Origin Flank Ready Former Packet Parcel Task Clear)
open Set
variable {l rightEnd : End w τ} {j : Task w τ}
  {A B : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {X : ℝ}

open DisjointCoreBack
open Decode (Signal Traced Arrangement Retained Grouped)
open Refresh (SweepResult workJobs)
open GuardWindowBridge.Schedule (Event)
variable {outcome : WideMem} {divHeap : Heap} {ds : List Signal}
abbrev Results (w : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  List (TwoPhaseEngine.Refine.Report (oldInner w τ) (edited w τ) (family w τ))
variable {rs : Results w τ} {pass : Pass a g rows τ outcome k}

def rack (w : Work root I J K G u b flip p xs h f src out) (events : List Event) (divHeap : Heap) :=
  Emit.eventHeap events ∪ (divHeap ∪ (w.ext ∪ f))

structure Tickets (pass : Pass a g rows τ outcome k) (divHeap : Heap) : Prop where
  split : Split (divHeap ∪ (w.ext ∪ f)) divHeap (w.ext ∪ f)
  keys : divHeap.keys = (dividers pass.events).toFinset
  log : Split (rack w pass.events divHeap) (Emit.eventHeap pass.events) (divHeap ∪ (w.ext ∪ f))
  unique : (pass.events.map Event.slot).Nodup
  separate : (dividers pass.events).Nodup
  read : ∀ e ∈ pass.events, e.row 2 = .ptr e.query.sep ∧
        SymbolicBridgeSearch.SymSepRow (divHeap ∪ (w.ext ∪ f)) e.query.sep e.query.z

theorem Tickets.contains (tk : Tickets pass divHeap) :
    Contains w.ext (rack w pass.events divHeap) := by
  intro i row rd
  exact (swapSplit tk.log).read
    ((swapSplit tk.split).read (TieBookWrapper.leftRead rd))

theorem Pass.tickets (p : Pass a g rows τ outcome k) {ids : List ℕ}
    (reg : Region p.result.heap (baseHeap w)
      (p.events.map Event.slot ++ ids ++ DisjointCoreBack.dividers p.events)) :
    ∃ divHeap, Tickets p divHeap ∧ Region outcome.heap (rack w p.events divHeap) ids ∧
      ∀ i ∈ ids, outcome.heap.lookup i = p.result.heap.lookup i := by
  obtain ⟨dv,sp,keys,after_,nd,_,read⟩ := p.dividers
  let base := dv ∪ (w.ext ∪ f)
  have slots : Split (rack w p.events dv) (Emit.eventHeap p.events) base :=
    ⟨rfl,fun i m n => p.split.sep i m ((after_.domain i).mpr (.inr n))⟩
  have old : Contains (rack w p.events dv) outcome.heap := by
    intro i r lk
    by_cases m : i ∈ Emit.eventHeap p.events
    · obtain ⟨a,h⟩ := Finmap.mem_iff.mp m
      exact (p.split.read h).trans ((slots.read h).symm.trans lk)
    rw [slots.eq,Finmap.lookup_union_right m] at lk
    exact (swapSplit p.split).read (after_.keep _ _ lk)
  have mem (i : ℕ) : i ∈ rack w p.events dv ↔
      i ∈ p.events.map Event.slot ∨ i ∈ DisjointCoreBack.dividers p.events ∨ i ∈ w.ext ∪ f := by
    rw [rack,Finmap.mem_union,←Finmap.mem_keys,Emit.event_keys,List.mem_toFinset,
      Finmap.mem_union,←Finmap.mem_keys,keys,List.mem_toFinset]
  have nd' := List.nodup_append.mp reg.unique
  have nd'' := List.nodup_append.mp nd'.1
  have away (i) (m : i ∈ ids) : i ∉ w.o ∧ i ∉ rack w p.events dv := by
    have off := reg.free i (List.mem_append_left _ (List.mem_append_right _ m))
    rw [baseHeap,Finmap.mem_union] at off
    rw [mem]
    exact ⟨(not_or.mp off).1,not_or.mpr ⟨fun h => nd''.2.2 i h i m rfl,
      not_or.mpr ⟨fun h => nd'.2.2 i (List.mem_append_right _ m) i h rfl,(not_or.mp off).2⟩⟩⟩
  have domain (i) := reg.domain i
  refine ⟨dv,⟨sp,keys,slots,nd''.1,nd,read⟩,⟨nd''.2.1,fun i m => (away i m).2,?_,old⟩,?_⟩
  · intro i
    have d := domain i
    rw [p.release.eq,Finmap.mem_union,List.mem_append,List.mem_append,baseHeap,Finmap.mem_union] at d
    by_cases m : i ∈ w.o
    · exact iff_of_false (p.release.sep i m) (not_or.mpr
        ⟨fun h => (away i h).1 m,fun h => p.release.sep i m ((Finmap.mem_iff.mpr
          (by obtain ⟨r,rd⟩ := Finmap.mem_iff.mp h;exact ⟨_,old _ _ rd⟩)))⟩)
    rw [mem];tauto
  intro i m
  rw [p.release.eq,Finmap.lookup_union_right (away i m).1]

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
