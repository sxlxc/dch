module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Sight
import Mathlib.Tactic

/-! A shift and the four saved query registers identify the same geometric equality. -/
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


abbrev Cross (w : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  EdgeEquality (oldInner w τ) (edited w τ) (family w τ)

def Observed (w : Work root I J K G u b flip p xs h f src out) (τ : Params) (r : Report)
    (i : Fin 24) (back : Bool) (e : Cross w τ) :=
  ∃ s q, Holds r.extra (pos back i) s ∧
    Contact.Result w.ext (!back) τ (w.data.lane (!b)) (w.data.lane b) (edited w τ) e s q

theorem Recorded.observed (look : Recorded w τ r i back l rightEnd)
    (arc : Refresh.Interval a τ z l rightEnd)
    (lost : flag r back i = .nil)
    {e : Cross w τ} (place : e.point.1 ∈ Icc l.point.1 rightEnd.point.1)
    (within : axis (!back) (firstX back l rightEnd) < axis (!back) e.point.1)
    (earliest : Inward.Before (!back) (oldInner w τ) (edited w τ)
      (firstX back l rightEnd) e.point.1) : Observed w τ r i back e := by
  obtain ⟨s,X,hold,res⟩ := look lost
  have below : roof (UpperChain (oldInner w τ)) e.point.1 ≤ roof (UpperChain (edited w τ)) e.point.1 :=
    by
      have on := Historical.endpoint_mem (SiteEnd.equality e)
      rw [discretize_exact] at on
      exact e.height.symm.trans_le (closure_iff_roof.mp (mem_clippedRegion.mp on).1).2
  rcases res.result with ⟨nil,_⟩|⟨d,q,rfl,ok⟩
  · exact (live_hit (c:=.equality e) arc look lost place ((hold 0).trans nil)).elim
  have same : d.point.1 = e.point.1 := by
    rcases lt_trichotomy (axis (!back) d.point.1) (axis (!back) e.point.1) with lt|eq|gt
    · have less := earliest _ ⟨res.range.1,lt⟩
      rw [Inward.reflected_roof,Inward.reflected_roof] at less
      have on : d.point ∈ upperClosure (edited w τ) :=
        (convex_upperClosure _).segment_subset ok.facing.1.1 ok.facing.2.1.1 ok.along
      exact (less.not_ge (d.height.symm.trans_le (closure_iff_roof.mp on).2)).elim
    · simpa only [Inward.reflected] using congrArg (axis (!back)) eq
    have less := res.above _ ⟨within,gt⟩
    rw [Inward.reflected_roof,Inward.reflected_roof] at less
    exact (less.not_ge below).elim
  have eq : d = e := SiteEnd.equality.inj
    (SiteEnd.column_injective (a₁:=SiteEnd.equality d) (a₂:=SiteEnd.equality e) same)
  exact ⟨s,q,hold,eq ▸ ok⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
