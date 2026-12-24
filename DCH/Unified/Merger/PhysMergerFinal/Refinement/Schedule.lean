module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Modes
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Pass
import Mathlib.Tactic

/-! Check the order of all old slots, including vacancies after the last queue record. -/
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


variable {d : Mixed.Sweep.WideMem}

def agrees (r : Report) (tags : Roles) (plans : List (Packet w τ)) :=
  plans.length ≤ 24 ∧ ∀ i, mode r tags i =
    (plans[i.val]?.map description).getD Mode.vacant

theorem Pass.modes (res : Pass a g rows τ d k) (book : Snapshot w t r)
    (read : Available a r τ) : agrees r (roles b w.sites) res.plans := by
  have len := res.origins.length_eq
  refine ⟨len.symm.trans_le w.small,?_⟩
  intro i
  by_cases lt : i.val < res.plans.length
  · have site : i.val < w.sites.length := lt.trans_eq len.symm
    have hist : i.val < w.hist.length := by simpa [Work.sites] using site
    have band : i.val < res.ctx.w.faces.part.live.bands.length :=
      lt.trans_eq res.aligned.length_eq.symm
    have tag := List.get_mem w.hist ⟨i.val,hist⟩
    have hd := res.order.aligned.get band hist
    have span := res.aligned.get band lt
    have origin := res.origins.get site lt
    have entry : w.sites[i.val]? = some (w.hist.get ⟨i.val,hist⟩).2 := by
      simp [Work.sites,hist]
    have eq : w.sites.get ⟨i.val,site⟩ = (w.hist.get ⟨i.val,hist⟩).2 := by
      simp [Work.sites]
    rw [eq] at origin
    rw [List.getElem?_eq_getElem lt]
    exact mode_of_entry a book read entry tag hd origin span.2
  have miss : w.sites[i.val]? = none := List.getElem?_eq_none (by omega)
  have one : roles b w.sites (Probe.pos false i) = .nil := by
    simp only [roles,Probe.pos,Bool.false_eq_true,ite_false,Fin.addCases_left,miss,Seek.target]
  have two : roles b w.sites (Probe.pos true i) = .nil := by
    simp only [roles,Probe.pos,ite_true,Fin.addCases_right,miss,Seek.target]
  rw [mode,one,two,List.getElem?_eq_none (by omega)]
  rfl

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
