module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Schedule
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Identify
import Mathlib.Tactic

/-! The stored register image determines all missing end pieces, including their physical crossing queries. -/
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

def Contacts (w : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (r : Report) (i : Fin 24) : Packet w τ → Prop
  | .reverse _ (.cut _) (.cut _) => True
  | .reverse .. => False
  | .probe _ west east => Identified w τ r i false west ∧ Identified w τ r i true east

theorem contacts (a : Enclosed w t) (book : Snapshot w t r) (read : Available a r τ)
    (entry : w.sites[i.val]? = some z) {tag : Bool} {band : Former w τ}
    {view : SpliceView} {L : Finset Shortcut} {plan : Packet w τ}
    (tagged : (tag,z) ∈ w.hist)
    (model : HistoricalRow τ view L band (tag,z))
    (origin : Origin w τ z plan) (fits : plan.Fits band.lo band.hi) :
    Contacts w τ r i plan := by
  cases plan with
  | reverse o lo hi =>
    cases lo <;> cases hi <;> cases o <;> simp only [Origin,Contacts] at origin ⊢
  | probe j west east =>
    obtain ⟨mem,low,high⟩ := origin
    have tag_ : tag = false := by
      cases tag
      · rfl
      exact (Refresh.separate w mem (List.mem_map.mpr
        ⟨_,List.mem_filter.mpr ⟨tagged,by simp⟩,rfl⟩)).elim
    subst tag
    obtain ⟨l,u,rfl,lo,hi⟩ : ∃ l u : End w τ, band = .ordinary (.normal l u) ∧
        z.lo.matches τ false l ∧ z.hi.matches τ true u := by
      cases band with
      | ordinary v => cases v with
        | normal => exact ⟨_,_,rfl,model.1,model.2.1⟩
        | inverted => exact model.elim
      | reversed v w => cases v <;> cases w <;> exact model.elim
    obtain ⟨arc,recs⟩ := read i z entry mem l u lo hi
    exact recognize book entry mem arc recs low high fits

theorem Pass.contacts (res : Pass a g rows τ d k) (book : Snapshot w t r)
    (read : Available a r τ) (i : Fin 24) (lt : i.val < res.plans.length) :
    Contacts w τ r i res.plans[i.val] := by
  have len := res.origins.length_eq
  have site : i.val < w.sites.length := lt.trans_eq len.symm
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
  exact Refinement.contacts a book read entry tag hd origin span.2

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
