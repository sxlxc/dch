module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Pass
import Mathlib.Tactic

/-! One physical output works simultaneously for all sufficiently small perturbations. -/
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

open Refresh (Aligned Parcel Packet Working Keys Walls)
open Launch (oldInner edited family)
open Mixed.Sweep (Item sites Input)
open TieBookWrapper (volume)
variable {v₀ : State} {plans : List (Packet w τ)}
open DisjointCoreBack
open Launch (oldInner edited family)
open GuardWindowBridge.Schedule (Event)
open Mixed.Sweep (resume)
open DisjointCoreTwoPhase (arg)
variable {outcome : WideMem} {j : ℕ}


theorem Pass.dividers (d : Pass a g rows τ outcome k) :
    ∃ divHeap : Heap, Split (divHeap ∪ (w.ext ∪ f)) divHeap (w.ext ∪ f) ∧
      divHeap.keys = (DisjointCoreBack.dividers d.events).toFinset ∧
      Region d.final (divHeap ∪ (w.ext ∪ f)) (d.ids ++ d.parked.flatMap SiteData.ids) ∧
      (DisjointCoreBack.dividers d.events).Nodup ∧
      (d.events.map Event.slot).Disjoint (DisjointCoreBack.dividers d.events) ∧
      ∀ e ∈ d.events, e.row 2 = .ptr e.query.sep ∧
        SymbolicBridgeSearch.SymSepRow (divHeap ∪ (w.ext ∪ f)) e.query.sep e.query.z :=
  Mixed.Sweep.release_partition (divider_rows d.history.legacy) d.release d.split d.region

theorem Pass.mono (d : Pass a g rows τ outcome k) (le : j ≤ k) :
    Nonempty (Pass a g rows τ outcome j) :=
  ⟨{d with paid := le.trans d.paid}⟩

theorem unique {m : Routine Wide 10} {s u v : WideMem} {k j n p}
    (first : m.Runs s u k j) (second : m.Runs s v n p) : u = v := by
  obtain ⟨x,eq,one,_⟩ := first.call
  obtain ⟨y,other,two,_⟩ := second.call
  exact eq.symm.trans ((congrArg m.memory (one.unique two).1).trans other)

theorem Prepared.common (ok : Prepared a r regs g rows n)
    (edit : PerturbedEdit I K b p xs J G flip) (legal : J.Legal) (c : Conditions w)
    (search : Bool → MergerBands.Update.Query)
    (room : g.keys.card + 24*itemRate*(volume I + xs.length) ≤ limit) :
    ∃ k outcome, (Forward.resume b).Runs (start w g rows) outcome k limit ∧
      ∀ᶠ τ in PerturbCmp.levels, Nonempty (Pass a g rows τ outcome k) := by
  have all := ok.levels edit legal c search room
  have any : ∃ k, ∃ outcome, (Forward.resume b).Runs (start w g rows) outcome k limit := by
    obtain ⟨_,k,outcome,run,_⟩ := all.exists
    exact ⟨k,outcome,run⟩
  obtain ⟨outcome,run⟩ := Nat.find_spec any
  refine ⟨_,outcome,run,?_⟩
  filter_upwards [all] with τ some
  obtain ⟨i,other,go,⟨d⟩⟩ := some
  rw [unique run go]
  exact d.mono (Nat.find_min' any ⟨_,go⟩)

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
