module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Observed
import Mathlib.Tactic

/-! Identify both reverse end pieces with their saved queries in the original slot. -/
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

variable {e : Cross w τ}
open Launch (oldInner edited family)

def Identified (w : Work root I J K G u b flip p xs h f src out) (τ : Params) (r : Report)
    (i : Fin 24) (back : Bool) (bs : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))) :=
  bs = [] ∨ ∃ e : Cross w τ, ∃ x, Observed w τ r i back e ∧
    bs = [if back then .reversed (.equality e) (.cut x) else .reversed (.cut x) (.equality e)]

theorem singleton_reverse {l r : ℝ} {S T U : Finset Point} {H : Finset Shortcut}
    {a b : ReverseEnd S T H}
    (tile : SiteBand.Tiling U l r [.reversed a b]) :
    l = a.column ∧ r = b.column ∧ a.column < b.column ∧
    ∀ x ∈ Ioo a.column b.column, roof (UpperChain U) x < roof (UpperChain S) x := by
  have ends {x y : ℝ} (t : SiteBand.Tiling (S:=S) (T:=T) (H:=H) U x y []) : x = y := by
    cases t; rfl
  cases tile with
  | cons _ sound width last =>
    exact ⟨rfl,(ends last).symm,width,sound.2.2⟩

theorem recognize (book : Snapshot w t r) (entry : w.sites[i.val]? = some z)
    (mem : z ∈ stream false w.hist) (arc : Refresh.Interval a τ z l rightEnd)
    (read : ∀ back, Recorded w τ r i back l rightEnd)
    (low : Flank w τ z false j.a A) (high : Flank w τ z true j.d B)
    (fits : (Parcel.probe j A B).Fits l.point.1 rightEnd.point.1) :
    Identified w τ r i false A ∧ Identified w τ r i true B := by
  obtain ⟨order,_,_,_,all⟩ := fits
  obtain ⟨west,east⟩ := all (sharpWindows _ _)
  have insideL := west.span
  have insideR := east.span
  have check := book.decisions z mem i entry
  constructor
  · rcases low with ⟨_,rfl⟩ | ⟨flag₀,e,x,h,rfl⟩
    · exact .inl rfl
    have tiles := west.tiling (arc.geo.roofSite.restrict le_rfl (order.1.le.trans insideR))
    obtain ⟨rflx,_,width,lt⟩ := singleton_reverse (a:=.cut x) (b:=.equality e) tiles
    change l.point.1 = x at rflx
    subst x
    have place : e.point.1 ≤ rightEnd.point.1 := by
      have := order.1.le.trans insideR
      rw [h] at this
      exact this
    refine .inr ⟨e,_,(read false).observed arc ((same_flag (check false) flag₀).mpr rfl)
      ⟨width.le,place⟩ width ?_,rfl⟩
    intro y hy
    exact arc.raw ⟨hy.1.le,hy.2.le.trans place⟩ (lt _ hy)
  rcases high with ⟨_,rfl⟩ | ⟨flag₀,e,x,h,rfl⟩
  · exact .inl rfl
  have tiles := east.tiling (arc.geo.roofSite.restrict (insideL.trans order.1.le) le_rfl)
  obtain ⟨_,rflx,width,lt⟩ := singleton_reverse (a:=.equality e) (b:=.cut x) tiles
  change rightEnd.point.1 = x at rflx
  subst x
  have place : l.point.1 ≤ e.point.1 := by
    have := insideL.trans order.1.le
    rw [h] at this
    exact this
  refine .inr ⟨e,_,(read true).observed arc ((same_flag (check true) flag₀).mpr rfl)
    ⟨place,width.le⟩ (neg_lt_neg width) ?_,rfl⟩
  intro y hy
  have west : e.point.1 < -y := lt_neg.mpr hy.2
  have east : -y < rightEnd.point.1 := neg_lt.mp hy.1
  exact arc.raw ⟨place.trans west.le,east.le⟩ (lt _ ⟨west,east⟩)

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
